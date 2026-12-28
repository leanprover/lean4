/*
Copyright (c) 2014-2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Leonardo de Moura, Gabriel Ebner, Sebastian Ullrich

.olean serialization and deserialization.
*/
#include <unordered_map>
#include <atomic>
#include <mutex>
#include <shared_mutex>
#include <vector>
#include <utility>
#include <string>
#include <sstream>
#include <fstream>
#include <algorithm>
#include <sys/stat.h>
#include <cerrno>
#include <cstring>
#include "runtime/thread.h"
#include "runtime/interrupt.h"
#include "runtime/sstream.h"
#include "runtime/hash.h"
#include "runtime/io.h"
#include "runtime/compact.h"
#include "runtime/buffer.h"
#include "runtime/string_ref.h"
#include "runtime/array_ref.h"
#include "runtime/option_ref.h"
#include "util/io.h"
#include "util/name_map.h"
#include "library/module.h"
#include "library/constants.h"
#include "library/time_task.h"
#include "library/util.h"
#include "githash.h"

#ifdef LEAN_WINDOWS
#include <windows.h>
#include <io.h>
#include <fcntl.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#include <fcntl.h>
#endif

// `MAP_FIXED_NOREPLACE` turns out to improve mmap hits in the snapshot use case but is exclusive to
// Linux 4.17+ and glibc 2.28+; as this is not a core use case and older kernels will silently
// ignore the flag, we simply define it conditionally.
#if defined(__linux__) && !defined(MAP_FIXED_NOREPLACE)
#define MAP_FIXED_NOREPLACE 0x100000
#endif

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#include <sanitizer/lsan_interface.h>
#endif
#endif

namespace lean {

namespace {
/** Read up to `n` bytes from `fd` into `buf`, handling `EINTR`. */
ssize_t readn(int fd, void * buf, size_t n) {
    size_t bytes_read_total = 0;
    while (bytes_read_total < n) {
        ssize_t bytes_read = read(fd, static_cast<char*>(buf) + bytes_read_total, n - bytes_read_total);
        if (bytes_read < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (bytes_read == 0) {
            break;
        }
        bytes_read_total += bytes_read;
    }
    return bytes_read_total;
}
}

/** Trivial RAII wrapper for file descriptors so we don't have to worry about `close` management. */
class file_descriptor {
private:
    int m_fd;
public:
    explicit file_descriptor(int fd) : m_fd(fd) {}

    // It should not be copyable
    file_descriptor(const file_descriptor&) = delete;
    file_descriptor& operator=(const file_descriptor&) = delete;

    file_descriptor(file_descriptor&& other) noexcept : m_fd(other.m_fd) {
        other.m_fd = -1;
    }

    ~file_descriptor() {
        if (m_fd != -1) {
            close(m_fd);
        }
    }

    int get() const { return m_fd; }
    operator bool() const { return m_fd != -1; }
};

// Bump when the layout or the meaning of the stored data changes (e.g. the `Expr` hash function),
// as external tools such as `leantar` reconstruct that data.
static constexpr uint8_t OLEAN_VERSION = 5;

/** On-disk format of a .olean file. */
struct olean_header {
    // 5 bytes: magic number
    char marker[5] = {'o', 'l', 'e', 'a', 'n'};
    // 1 byte: `OLEAN_VERSION`
    uint8_t version;
    // 1 byte of flags:
    // * bit 0: up to version 4, whether persisted bignums use the GMP encoding rather than the
    //   built-in `mpz` one; always unset since version 5, where bignums are scalar arrays (see
    //   `Init.Data.Nat.BigRuntime`)
    // * bit 1-7: reserved
    uint8_t flags = 0b0;
    // 33 bytes: Lean version string, padded with '\0' to the right
    // e.g. "4.12.0-nightly-2024-10-18". Other suffixes after the version
    // triple currently in use are `-rcN` for some `N` and `-pre` for any
    // other non-release commit. Not necessarily null-terminated.
    char lean_version[33];
    // 81b008650766442a0dfa9faa796e4588c9d7d3a1
    // 40 bytes: build githash, padded with `\0` to the right
    char githash[40];
    // address at which the beginning of the file (including header) is attempted to be mmapped
    size_t base_addr;
    // The fixed header is followed by these length-prefixed sections:
    //   size_t   data_size                                // byte length of the compacted data
    //   compacted data                                    // `data_size` bytes
    //   uint32_t num_closure_offsets
    //   num_closure_offsets × uint64_t                    // data-relative closure `m_fun` offsets
    //   uint32_t num_libs                                 // closure fn-pointer relocation table
    //   num_libs × (size_t base_addr, uint32_t id_len, char id[id_len])  // used libs
    size_t data[];
};
// make sure we don't have any padding bytes, which also ensures `data` is properly aligned
static_assert(sizeof(olean_header) == 5 + 1 + 1 + 33 + 40 + sizeof(size_t), "olean_header must be packed");


// Compactor external object: wraps a live `object_compactor` for incremental compaction.
// Keeping the full compactor alive preserves both the `obj_table` (pointer-identity dedup)
// and the `max_sharing_table` (structural dedup) across sequential `lean_compacted_region_save`
// calls so that objects shared between parts are emitted exactly once.

static lean_external_class * g_compactor_class = nullptr;

static void compactor_finalizer(void * data) {
    delete static_cast<object_compactor *>(data);
}

static void compactor_foreach(void *, b_lean_obj_arg) {
    // no Lean object references to trace
}

static void ensure_compactor_class() {
    if (!g_compactor_class) {
        g_compactor_class = lean_register_external_class(compactor_finalizer, compactor_foreach);
    }
}

static lean_object * mk_compactor(void * base_addr, std::vector<region_view> dep_regions,
                                  bool allow_closures) {
    ensure_compactor_class();
    return lean_alloc_external(g_compactor_class,
        new object_compactor(base_addr, std::move(dep_regions), allow_closures));
}

static object_compactor * to_compactor(lean_object * o) {
    return static_cast<object_compactor *>(lean_get_external_data(o));
}

// Field layout of the Lean `CompactedRegion` structure (see `Lean/CompactedRegion.lean`). A region
// is identified with its whole mapping: object fields 0 = `filePath`, 1 = `root`
// (a `NonScalar` pointer to the root object); usize slots 2..4 = `size` (mapping size), `baseAddr`
// (logical mapping base), `bufferOffset` (`root - mappingBase`); a uint8 `isMemoryMapped` at byte
// offset `sizeof(void*) * 5`.
static char * region_root(b_obj_arg r)      { return reinterpret_cast<char *>(lean_ctor_get(r, 1)); }
static size_t region_size(b_obj_arg r)      { return lean_ctor_get_usize(r, 2); }
static size_t region_base_addr(b_obj_arg r) { return lean_ctor_get_usize(r, 3); }
// `root` may legitimately sit below the mapping base (its object can be deduplicated into a
// lower-addressed dep), making `bufferOffset` "negative"; recover the base in integer space so the
// wrap is defined rather than UB pointer arithmetic.
static char * region_buffer(b_obj_arg r) {
    return reinterpret_cast<char *>(reinterpret_cast<uintptr_t>(region_root(r)) - lean_ctor_get_usize(r, 4));
}

// Extract address-range views from an `Array CompactedRegion` for cross-region pointer relocation.
// The view spans the whole mapping (`[buffer, buffer + size)` at logical `baseAddr`); since pointers
// only ever target objects in the data section, the header/trailer slack is harmless.
static std::vector<region_view> extract_dep_regions(b_obj_arg odep_regions) {
    std::vector<region_view> result;
    size_t n = lean_array_size(odep_regions);
    result.reserve(n);
    for (size_t i = 0; i < n; i++) {
        b_obj_arg r = lean_array_get_core(odep_regions, i);
        result.push_back({ region_buffer(r), region_size(r),
                           reinterpret_cast<void *>(region_base_addr(r)) });
    }
    return result;
}

// --- Lib table helpers for closure fn ptr relocation ---

static void write_lib_table(std::ostream & out, std::vector<lib_info> const & libs) {
    uint32_t n = libs.size();
    out.write(reinterpret_cast<char const *>(&n), sizeof(n));
    for (lib_info const & lib : libs) {
        out.write(reinterpret_cast<char const *>(&lib.base_addr), sizeof(lib.base_addr));
        uint32_t len = lib.id.size();
        out.write(reinterpret_cast<char const *>(&len), sizeof(len));
        out.write(lib.id.data(), len);
    }
}

static size_t lib_table_size(std::vector<lib_info> const & libs) {
    size_t sz = sizeof(uint32_t); // num_libs
    for (lib_info const & lib : libs) {
        sz += sizeof(size_t) + sizeof(uint32_t) + lib.id.size();
    }
    return sz;
}


// Copies `n` bytes at `p` to `dst` and advances `p`, checking that they lie before `end`.
static void read_bytes(char const * & p, char const * end, void * dst, size_t n) {
    if (static_cast<size_t>(end - p) < n)
        throw exception("unexpected end of file");
    memcpy(dst, p, n);
    p += n;
}

// Parse the closure fn-pointer relocation table from `p` (pointing at `num_libs` in the loaded
// file, which ends at `end`) into sorted `(saved_base, delta)` pairs.
static std::vector<std::pair<size_t, ptrdiff_t>> read_lib_table_from_buffer(char const * p, char const * end) {
    std::vector<std::pair<size_t, ptrdiff_t>> relocs;
    uint32_t n;
    read_bytes(p, end, &n, sizeof(n));
    if (n == 0) return relocs;
    std::vector<lib_info> current_libs = get_loaded_libs();
    for (uint32_t i = 0; i < n; i++) {
        size_t old_base;
        read_bytes(p, end, &old_base, sizeof(old_base));
        uint32_t len;
        read_bytes(p, end, &len, sizeof(len));
        std::string id(len, '\0');
        read_bytes(p, end, &id[0], len);
        size_t new_base = 0;
        bool found = false;
        for (lib_info const & lib : current_libs) {
            if (lib.id == id) {
                new_base = lib.base_addr;
                found = true;
                break;
            }
        }
        if (!found)
            throw exception((sstream() << "library required for closure relocation is not loaded "
                                          "in this process: '" << id << "'").str());
        ptrdiff_t delta = static_cast<ptrdiff_t>(new_base) - static_cast<ptrdiff_t>(old_base);
        relocs.push_back({old_base, delta});
    }
    std::sort(relocs.begin(), relocs.end());
    return relocs;
}

extern "C" LEAN_EXPORT object * lean_compacted_region_save(b_obj_arg ofname, b_obj_arg mod, b_obj_arg odata,
                                                           b_obj_arg odep_regions, obj_arg oprev,
                                                           uint8 allow_closures_u8) {
    // `mmap` addresses must be page-aligned. The default (non-huge) page size on x86-64 is 4KB;
    // `MapViewOfFileEx` addresses must be aligned to the "memory allocation granularity" (64KB).
    const size_t ALIGN = 1LL<<16;
    bool allow_closures = allow_closures_u8 != 0;

    option_ref<object_ref> prev(oprev);
    object_ref cs_obj;
    if (prev) {
        cs_obj = prev.get_val();
    } else {
        // Derive a base address that is uniformly distributed but deterministic, and should most
        // likely work for `mmap` on all interesting platforms.
        // NOTE: an overlapping/non-compatible base address does not prevent the module from being
        // imported, merely from using `mmap` for that.
        // Start with a hash of the module name. While our string hash is a dubious 32-bit
        // algorithm, the mixing of multiple `Name` parts seems to result in a nicely distributed
        // 64-bit output.
        size_t base_addr = name(mod, true).hash();
        // x86-64 user space is currently limited to the lower 47 bits
        // (https://en.wikipedia.org/wiki/X86-64#Virtual_address_space_details).
        // On Linux at least, the stack grows down from ~0x7fff... followed by shared libraries,
        // so reserve a bit of space for them (0x7fff...-0x7f00... = 1TB).
        base_addr = base_addr % 0x7f0000000000;
        base_addr = base_addr & ~(ALIGN - 1);
        std::vector<region_view> dep_regions = extract_dep_regions(odep_regions);
        cs_obj = object_ref(mk_compactor(reinterpret_cast<void *>(base_addr),
                                         std::move(dep_regions), allow_closures));
    }

    object_compactor & compactor = *to_compactor(cs_obj.raw());

    char const * olean_fn = lean_string_cstr(ofname);
    // We first write to a temp file and then move it to the correct path (possibly deleting an
    // older file) so that we neither expose partially-written files nor modify possibly
    // memory-mapped files.
#ifdef LEAN_WINDOWS
    uint32_t pid = GetCurrentProcessId();
#else
    uint32_t pid = getpid();
#endif
    std::string olean_tmp_fn = std::string(olean_fn) + ".tmp." + std::to_string(pid);

    try {
        std::ofstream out(olean_tmp_fn, std::ios_base::binary);

        // NOTE: each section's data MUST be reserved in the compactor buffer, even when
        // trailing the actual compactor data, so that any follow-up compaction stays in sync
        // instead of attempting to map on top of the trailing data
        if (compactor.size() % ALIGN != 0) {
            compactor.alloc(ALIGN - (compactor.size() % ALIGN));
        }
        size_t file_offset = compactor.size();

        compactor.alloc(sizeof(olean_header));
        olean_header header = {};
        header.version = OLEAN_VERSION;
        header.base_addr = reinterpret_cast<size_t>(compactor.base_addr()) + file_offset;
        strncpy(header.lean_version, get_short_version_string().c_str(), sizeof(header.lean_version));
        strncpy(header.githash, LEAN_GITHASH, sizeof(header.githash));
        out.write(reinterpret_cast<char *>(&header), sizeof(header));

        // `data_size`: reserve its slot now so the data lands at the right buffer offset (and
        // stays `size_t`-aligned: 88 + 8 = 96); its value is only known once the data is
        // serialized, so it is written just below.
        compactor.alloc(sizeof(size_t));

        compactor(odata);

        size_t data_offset = file_offset + sizeof(olean_header) + sizeof(size_t);
        size_t data_size = compactor.size() - data_offset;
        out.write(reinterpret_cast<char const *>(&data_size), sizeof(data_size));
        out.write(static_cast<char const *>(compactor.data()) + data_offset, data_size);

        // Read everything we need from the compactor buffer now: the trailer `alloc`s below
        // may reallocate it. `used_libs()` maps each recorded closure fn pointer to its
        // library; only those libraries are written. `file_offsets` are this part's closure
        // `m_fun` offsets made data-section-relative.
        std::vector<lib_info> used_libs = compactor.used_libs();
        std::vector<size_t> & all_offsets = compactor.closure_offsets();
        std::vector<uint64_t> file_offsets;
        for (size_t off : all_offsets) {
            file_offsets.push_back(static_cast<uint64_t>(off - data_offset));
        }
        // Clear so a chained next part accumulates only its own closures.
        all_offsets.clear();

        // Closure section.
        uint32_t num_closure_offsets = static_cast<uint32_t>(file_offsets.size());
        // A single reservation, as `alloc` rounds up to 8 bytes: without closures, the reserved
        // size then equals the file size, from which `leantar` derives the next part's address.
        compactor.alloc(sizeof(num_closure_offsets) + file_offsets.size() * sizeof(uint64_t) +
                        lib_table_size(used_libs));
        out.write(reinterpret_cast<char const *>(&num_closure_offsets), sizeof(num_closure_offsets));
        if (!file_offsets.empty()) {
            out.write(reinterpret_cast<char const *>(file_offsets.data()),
                      file_offsets.size() * sizeof(uint64_t));
        }

        // Relocation table: only the libraries containing a compacted closure's fn pointer.
        write_lib_table(out, used_libs);
        out.close();
        // Note that close itself can fail to flush, so this must be last.
        if (out.fail()) {
            // No need to include the filename here, the `catch` below adds that.
            // TODO: use libuv for file IO so that we can report _why_ the stream failed in the
            // IO.Error type; `errno` is not reliable set by iostream.
            throw exception((sstream() << "failed to create file").str());
        }
    } catch (exception & ex) {
        std::remove(olean_tmp_fn.c_str());
        return io_result_mk_error((sstream() << "failed to write '" << olean_fn << "': " << ex.what()).str());
    }

    // Atomic rename
    while (std::rename(olean_tmp_fn.c_str(), olean_fn) != 0) {
#ifdef LEAN_WINDOWS
        if (errno == EEXIST) {
            // Memory-mapped files can be deleted starting with Windows 10 using "POSIX semantics".
            HANDLE h_olean_fn = CreateFile(olean_fn, GENERIC_READ | DELETE, FILE_SHARE_READ | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
            if (h_olean_fn == INVALID_HANDLE_VALUE) {
                return io_result_mk_error((sstream() << "failed to open '" << olean_fn << "': " << GetLastError()).str());
            }
            FILE_DISPOSITION_INFO_EX fdi = { FILE_DISPOSITION_FLAG_DELETE | FILE_DISPOSITION_FLAG_POSIX_SEMANTICS };
            if (SetFileInformationByHandle(h_olean_fn, static_cast<FILE_INFO_BY_HANDLE_CLASS>(21) /* FileDispositionInfoEx */, &fdi, sizeof(fdi)) != 0) {
                lean_always_assert(CloseHandle(h_olean_fn));
                continue;
            } else {
                return io_result_mk_error((sstream() << "failed to delete '" << olean_fn << "': " << GetLastError()).str());
            }
        }
#endif
        return io_result_mk_error((sstream() << "failed to write '" << olean_fn << "': " << errno << " " << strerror(errno)).str());
    }

    return io_result_mk_ok(cs_obj.steal());
}

static object * mk_compacted_region(b_obj_arg ofname, object * root,
                                    char * buffer, size_t base_addr, size_t full_sz, bool is_mmap) {
    object * r = lean_alloc_ctor(0, 2, sizeof(size_t) * 3 + 1);
    lean_inc(ofname);
    lean_ctor_set(r, 0, ofname);
    lean_ctor_set(r, 1, root);
    lean_ctor_set_usize(r, 2, full_sz);
    lean_ctor_set_usize(r, 3, base_addr);
    // Integer subtraction: `root` may be below `buffer` (see `region_buffer`), and the two can be
    // unrelated allocations, so a pointer subtraction would be UB.
    lean_ctor_set_usize(r, 4, reinterpret_cast<uintptr_t>(root) - reinterpret_cast<uintptr_t>(buffer));
    lean_ctor_set_uint8(r, sizeof(void*) * 5, is_mmap ? 1 : 0);
    return r;
}

// Releases the memory of a loaded compacted region, which is either a file mapping or a `malloc`ed
// copy of the file.
static void release_region_buffer(char * buffer, size_t size, bool is_mmap) {
    if (is_mmap) {
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
        __lsan_unregister_root_region(buffer, size);
#endif
#endif
#ifdef LEAN_WINDOWS
        lean_always_assert(UnmapViewOfFile(buffer));
#else
        lean_always_assert(munmap(buffer, size) == 0);
#endif
    } else {
        free_sized(buffer, size);
    }
}

// Implements `Lean.CompactedRegion.read`. Loads a compacted region from disk. `odep_regions`
// carries `CompactedRegion`s whose address ranges must be known to resolve cross-region pointers
// in this file. Returns `(α × CompactedRegion)`, where `α` is the type the Lean caller asks the
// root to be interpreted as — the C side does no type checking and the caller is responsible for
// using a type compatible with what was saved (see `CompactedRegion.read`).
static object * compacted_region_read_core(b_obj_arg ofname, b_obj_arg odep_regions) {
    std::string olean_fn(lean_string_cstr(ofname));
    try {
        std::vector<region_view> dep_regions = extract_dep_regions(odep_regions);
#ifdef LEAN_WINDOWS
        HANDLE h_file = CreateFile(olean_fn.c_str(), GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
        if (h_file == INVALID_HANDLE_VALUE) {
            return io_result_mk_error((sstream() << "failed to open file '" << olean_fn << "': " << GetLastError()).str());
        }
        int raw_fd = _open_osfhandle((intptr_t)h_file, _O_RDONLY);
        if (raw_fd == -1) {
            CloseHandle(h_file);
            return io_result_mk_error((sstream() << "failed to convert handle to fd for '" << olean_fn << "'").str());
        }
        file_descriptor fd(raw_fd);
#else
        file_descriptor fd(open(olean_fn.c_str(), O_RDONLY));
        if (!fd) {
            return io_result_mk_error((sstream() << "failed to open file '" << olean_fn << "': " << strerror(errno)).str());
        }
#endif

        struct stat st;
        if (fstat(fd.get(), &st) == -1) {
            return io_result_mk_error((sstream() << "failed to stat file '" << olean_fn << "': " << strerror(errno)).str());
        }
        size_t size = st.st_size;

        olean_header default_header = {};
        olean_header header;
        ssize_t read_size = readn(fd.get(), &header, sizeof(header));
        if (read_size < 0) {
            return io_result_mk_error((sstream() << "failed to read file '" << olean_fn << "': " << strerror(errno)).str());
        }
        if (read_size != sizeof(header)
            || memcmp(header.marker, default_header.marker, sizeof(header.marker)) != 0) {
            return io_result_mk_error((sstream() << "failed to read file '" << olean_fn << "', invalid header").str());
        }
        if (header.version != OLEAN_VERSION || header.flags != default_header.flags
#ifdef LEAN_CHECK_OLEAN_VERSION
            || strncmp(header.githash, LEAN_GITHASH, sizeof(header.githash)) != 0
#endif
        ) {
            return io_result_mk_error((sstream() << "failed to read file '" << olean_fn << "', incompatible header").str());
        }
        char * base_addr = reinterpret_cast<char *>(header.base_addr);

        char * buffer = nullptr;
        bool is_mmap = false;
        int mmap_errno = 0;

        // Map file COW-writable. The fallback walk in `region_reader::read()` writes
        // fixed pointers back into the region's memory when any dep region didn't land at its
        // saved `base_addr`, so the mapping must be writable. Files with closures additionally patch
        // closure fn pointers in place. Unwritten pages remain shared with the page cache under
        // `MAP_PRIVATE` regardless of protection, so `PROT_WRITE` is free when no fixup happens.
#ifdef LEAN_MMAP
#ifdef LEAN_WINDOWS
        HANDLE h_map = CreateFileMapping(h_file, NULL, PAGE_WRITECOPY, 0, 0, NULL);
        if (h_map != NULL) {
            // `FILE_MAP_COPY` already implies read+copy-on-write; OR'ing with `FILE_MAP_READ`
            // silently degrades the mapping to read-only and turns the fix-up walk's pointer
            // writes into access violations.
            buffer = static_cast<char *>(MapViewOfFileEx(h_map, FILE_MAP_COPY, 0, 0, 0, base_addr));
            lean_always_assert(CloseHandle(h_map));
            if (buffer && buffer == base_addr) {
                is_mmap = true;
            } else if (buffer) {
                lean_always_assert(UnmapViewOfFile(buffer));
                buffer = nullptr;
            }
        }
#else
        // On Linux 4.17+ kernels, `MAP_FIXED_NOREPLACE` makes the kernel atomically reject the
        // mapping if `base_addr` is already taken; older kernels silently ignore the bit. macOS
        // doesn't expose the flag at all (see top-of-file fallback). The post-check + cleanup
        // `munmap` handles every "did not land at `base_addr`" case uniformly.
        int mmap_flags = MAP_PRIVATE
#ifdef MAP_FIXED_NOREPLACE
            | MAP_FIXED_NOREPLACE
#endif
            ;
        buffer = static_cast<char *>(mmap(base_addr, size, PROT_READ | PROT_WRITE,
            mmap_flags, fd.get(), 0));
        if (buffer != MAP_FAILED && buffer == base_addr) {
            is_mmap = true;
        } else {
            if (buffer != MAP_FAILED) munmap(buffer, size);
            else mmap_errno = errno;
            buffer = nullptr;
        }
#endif
#endif

        // A `--incr-load` snapshot bakes the whole environment into the region, including mutable
        // `IO.Ref`s (e.g. each `RealizationContext.realizeMapRef`). Realizing on top of a loaded
        // snapshot stores freshly heap-allocated objects through such a ref; their only root is the
        // ref cell, which lives inside this mapping. LSan does not scan the mapping, so it would
        // report those objects as leaks. Register the mapping as a root region so LSan follows the
        // in-region refs. (The malloc fallback below is covered by `__lsan_ignore_object` instead.)
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
        if (is_mmap)
            __lsan_register_root_region(buffer, size);
#endif
#endif

        if (!buffer) {
            static bool report = getenv("LEAN_BUILD_WORKER_HEAP_REPORT") != nullptr;
            if (report)
                fprintf(stderr, "build worker: copied instead of mapped: %zu KB, base %p, %s: %s\n",
                        static_cast<size_t>(size) >> 10, static_cast<void *>(base_addr), strerror(mmap_errno), olean_fn.c_str());
            buffer = static_cast<char *>(malloc(size));
            if (!buffer) {
                sstream msg;
                msg << "failed to allocate " << size << " bytes for file '" << olean_fn << "'";
                if (mmap_errno != 0) {
                    msg << " after mapping it failed: " << strerror(mmap_errno);
                }
#ifdef __linux__
                // Each mapped .olean takes one memory mapping, so large imports can exhaust the
                // per-process limit, which then also makes large `malloc`s fail.
                if (mmap_errno == ENOMEM) {
                    msg << "; the process may have reached its memory mapping limit, which can be raised with "
                        << "`sysctl vm.max_map_count=1048576`";
                }
#endif
                return io_result_mk_error(msg.str());
            }
            lseek(fd.get(), 0, SEEK_SET);
            ssize_t r = readn(fd.get(), buffer, size);
            if (r < 0 || r != static_cast<ssize_t>(size)) {
                int read_errno = errno;
                free(buffer);
                sstream msg;
                msg << "failed to read file '" << olean_fn << "'";
                if (r < 0) msg << ": " << strerror(read_errno);
                return io_result_mk_error(msg.str());
            }
            // The buffer outlives this call (its lifetime is the Lean `CompactedRegion`'s, freed by
            // `lean_compacted_region_free`). It is only reached through interior pointers (the
            // region's `root` and the objects read out of it), and a persistent/`leakEnv` region is
            // never freed at all, so tell LeakSanitizer not to report it. Under `mmap` (the common
            // path) the buffer is not a heap allocation and needs no such treatment.
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
            __lsan_ignore_object(buffer);
#endif
#endif
        }

        try {
            std::vector<std::pair<size_t, ptrdiff_t>> lib_relocs;
            std::vector<size_t> closure_offsets;
            // The checks below only validate the section framing against the file size, which detects
            // truncated files. The compacted data itself is trusted.
            char const * p = buffer + sizeof(olean_header);
            char const * end = buffer + size;
            size_t data_size;
            read_bytes(p, end, &data_size, sizeof(data_size));
            if (data_size > static_cast<size_t>(end - p))
                throw exception("unexpected end of file");
            size_t data_section_off = sizeof(olean_header) + sizeof(size_t);
            size_t data_section_sz = data_size;
            p += data_size;
            uint32_t num_closure_offsets;
            read_bytes(p, end, &num_closure_offsets, sizeof(num_closure_offsets));
            if (num_closure_offsets > 0) {
                if (num_closure_offsets > static_cast<size_t>(end - p) / sizeof(uint64_t))
                    throw exception("unexpected end of file");
                closure_offsets.reserve(num_closure_offsets);
                for (uint32_t i = 0; i < num_closure_offsets; i++) {
                    uint64_t off;
                    read_bytes(p, end, &off, sizeof(off));
                    if (data_size < sizeof(void*) || off > data_size - sizeof(void*))
                        throw exception("closure offset out of bounds");
                    closure_offsets.push_back(static_cast<size_t>(off));
                }
                lib_relocs = read_lib_table_from_buffer(p, end);
            }

            region_reader reader(
                data_section_sz, buffer + data_section_off,
                base_addr + data_section_off,
                std::move(dep_regions),
                std::move(lib_relocs), std::move(closure_offsets));
            object * mod = reader.read();
            object * pair = alloc_cnstr(0, 2, 0);
            cnstr_set(pair, 0, mod);
            // The Lean region is framed by its whole mapping (`buffer`, `base_addr` = the mapped-at
            // logical address, `size` = the file size), not the inner data section.
            cnstr_set(pair, 1, mk_compacted_region(ofname, mod,
                buffer, reinterpret_cast<size_t>(base_addr), size, is_mmap));
            return io_result_mk_ok(pair);
        } catch (...) {
            release_region_buffer(buffer, size, is_mmap);
            throw;
        }
    } catch (exception & ex) {
        return io_result_mk_error((sstream() << "failed to read '" << olean_fn << "': " << ex.what()).str());
    }
}

/* PROTOTYPE (shared build process): in shared process mode, many module elaborations run in this
   one process. Compacted regions are then read once per file and never freed, so all importers
   share one mapping at the file's base address. Without the cache, a second read of the same file
   cannot map at the base address and falls back to a private relocated copy. */
extern "C" size_t lean_request_suspend();
extern "C" object * lean_request_resume(size_t token);
static std::atomic<bool> g_shared_process(false);
static std::atomic<size_t> g_region_cache_hits(0);
static std::atomic<size_t> g_region_cache_misses(0);

extern "C" LEAN_EXPORT uint8_t lean_is_shared_process() {
    return g_shared_process.load(std::memory_order_relaxed);
}

/* Whether a shared process frees the data of an elaboration when it ends. With
   `LEAN_BUILD_WORKER_LEAK`, it keeps the data forever, as a `lean` process that elaborates one
   file does: header environments are leaked, the state of asynchronous tasks is marked
   persistent, and the snapshot tree is forgotten. */
static std::atomic<bool> g_shared_process_freeing(false);

extern "C" LEAN_EXPORT uint8_t lean_is_shared_process_freeing() {
    return g_shared_process_freeing.load(std::memory_order_relaxed);
}

extern "C" LEAN_EXPORT obj_res lean_enable_shared_process() {
    g_shared_process.store(true);
    char const * leak = getenv("LEAN_BUILD_WORKER_LEAK");
    // with request heaps, an elaboration keeps its data until its heap is destroyed
    char const * heaps = getenv("LEAN_BUILD_WORKER_HEAPS");
    g_shared_process_freeing.store(!(leak && *leak) && !(heaps && *heaps));
    return box(0);
}

extern "C" LEAN_EXPORT void lean_shared_region_cache_counts(size_t * hits, size_t * misses) {
    *hits = g_region_cache_hits.load();
    *misses = g_region_cache_misses.load();
}

/* Returns `(hits, misses)` of the shared region cache as a boxed pair of `Nat`s. */
extern "C" LEAN_EXPORT obj_res lean_shared_region_cache_stats() {
    object * r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, lean_usize_to_nat(g_region_cache_hits.load()));
    lean_ctor_set(r, 1, lean_usize_to_nat(g_region_cache_misses.load()));
    return r;
}

extern "C" LEAN_EXPORT object * lean_compacted_region_read(b_obj_arg ofname, b_obj_arg odep_regions) {
    if (!lean_is_shared_process())
        return compacted_region_read_core(ofname, odep_regions);
    // never destroyed: threads can outlive static destructors
    static std::shared_mutex * mutex = new std::shared_mutex();
    static std::unordered_map<std::string, object *> * cache = new std::unordered_map<std::string, object *>();
    std::string fn(lean_string_cstr(ofname));
    {
        std::shared_lock<std::shared_mutex> lock(*mutex);
        auto it = cache->find(fn);
        if (it != cache->end()) {
            g_region_cache_hits.fetch_add(1, std::memory_order_relaxed);
            // persistent, so no `inc` needed
            return lean_io_result_mk_ok(it->second);
        }
    }
    // Reads are serialized so that two importers cannot race for the same base address.
    std::unique_lock<std::shared_mutex> lock(*mutex);
    auto it = cache->find(fn);
    if (it != cache->end()) {
        g_region_cache_hits.fetch_add(1, std::memory_order_relaxed);
        return lean_io_result_mk_ok(it->second);
    }
    // The region handle and the result pair outlive the request that reads the file first.
    object * r;
    {
        struct suspension {
            size_t m_token = lean_request_suspend();
            ~suspension() { lean_request_resume(m_token); }
        } guard;
        // the handle keeps the file name
        object * oname = lean_mk_string(fn.c_str());
        r = compacted_region_read_core(oname, odep_regions);
        lean_dec(oname);
    }
    if (io_result_is_ok(r)) {
        g_region_cache_misses.fetch_add(1, std::memory_order_relaxed);
        object * v = io_result_get_value(r);
        // The pair and the region handle are fresh; the root already is persistent.
        lean_mark_persistent(v);
        cache->insert({fn, v});
    }
    return r;
}

extern "C" LEAN_EXPORT obj_res lean_compacted_region_free(obj_arg region) {
    // PROTOTYPE: shared regions are referenced by the cache and by other environments
    if (lean_is_shared_process())
        return lean_io_result_mk_ok(lean_box(0));
    char * buffer = region_buffer(region);
    size_t full_sz = region_size(region);
    bool is_mmap = lean_ctor_get_uint8(region, sizeof(void*) * 5) != 0;
    // `root` points into the buffer we are about to release. Overwrite it with a scalar so that
    // decrementing this structure now, or any reference to it that outlives the `free` (e.g. one
    // still sitting in `env.header.regions`), does not dereference freed memory. The old value is a
    // refcount-free buffer object, so it needs no decrement.
    lean_ctor_set(region, 1, lean_box(0));
    lean_dec_ref(region);
    release_region_buffer(buffer, full_sz, is_mmap);
    return lean_io_result_mk_ok(lean_box(0));
}

}
