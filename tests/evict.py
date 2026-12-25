#!/usr/bin/env python3

import argparse
import glob
import json
import os
import subprocess
import sys
from pathlib import Path


def matching_files(patterns: list[str]) -> list[str]:
    files = [
        path
        for pattern in patterns
        for path in glob.glob(pattern, recursive=True)
        if os.path.isfile(path)
    ]
    if not files:
        sys.exit(f"error: globs matched no files: {patterns}")
    return files


def evict_files(files: list[str]) -> None:
    for path in files:
        fd = os.open(path, os.O_RDONLY)
        try:
            # The kernel keeps pages that are not written to disk yet, such as those of a file
            # from a build that just finished.
            os.fsync(fd)
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        finally:
            os.close(fd)


def read_files(files: list[str]) -> None:
    for path in files:
        with open(path, "rb") as f:
            while f.read(1 << 22):
                pass


def evict(patterns: list[str]) -> None:
    evict_files(matching_files(patterns))


def fully_cached(files: list[str]) -> set[str]:
    """The files whose pages are all in the page cache, according to `fincore` from util-linux."""
    page_size = os.sysconf("SC_PAGESIZE")
    cached = set()
    for i in range(0, len(files), 1000):
        try:
            # `fincore` exits with an error if it cannot open a file, but still reports the rest.
            output = subprocess.run(
                ["fincore", "--bytes", "--json", "--output", "PAGES,SIZE,FILE", *files[i : i + 1000]],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                check=False,
            ).stdout
            rows = json.loads(output)["fincore"]
        except (OSError, ValueError, KeyError):
            # Without `fincore`, no file counts as cached, and every call resets all files.
            return set()
        for row in rows:
            if int(row["pages"]) >= (int(row["size"]) + page_size - 1) // page_size:
                cached.add(row["file"])
    return cached


def marker_text(patterns: list[str], marker: Path) -> str:
    # The marker names its own inode. A copy of the marker, such as one in a copy of the build
    # directory, then does not vouch for the copied files, which are in the state that the copy
    # left them in.
    stat = marker.stat()
    return "\n".join([*patterns, f"{stat.st_dev}:{stat.st_ino}"])


def stale_files(files: list[str], patterns: list[str], marker: Path) -> list[str]:
    """The files that are not known to be in the state that the last `recache` left them in."""
    try:
        if marker.read_text() != marker_text(patterns, marker):
            return files
        last_reset = marker.stat().st_mtime_ns
    except OSError:
        return files
    unchanged = [path for path in files if os.stat(path).st_ctime_ns < last_reset]
    cached = fully_cached(unchanged)
    return [path for path in files if path not in cached]


def recache(patterns: list[str], marker: Path | None = None) -> int:
    """
    Bring the files into a fixed page cache state: fully cached, by sequential reads.
    Return the number of files that needed it.

    The resident set size of a process that maps a file depends on which of the file's pages
    are in the page cache and on how they got there, because the kernel also maps cached pages
    next to the ones the process reads. The state that earlier writes and reads leave behind
    varies between runs, so `maxrss` does too unless the state is reset first.

    Evicting and reading all files takes seconds. With a marker file, only the first call does
    that. Later calls skip the files that did not change since the previous call and that are
    still fully cached. `fincore` does not report how a file got into the page cache, so a
    file that was evicted and then loaded again in full by something else passes as unchanged.
    Files from a build do not, because they are newer than the marker.
    """
    files = matching_files(patterns)
    if marker is not None:
        files = stale_files(files, patterns, marker)
        # Take the time of the reset from the file system, before the reset starts, so that it
        # compares correctly with the change times of files written while the reset runs.
        new_marker = marker.with_name(marker.name + ".tmp")
        new_marker.touch()
        new_marker.write_text(marker_text(patterns, new_marker))
    evict_files(files)
    read_files(files)
    if marker is not None:
        new_marker.replace(marker)
    return len(files)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Evict files from the page cache.")
    parser.add_argument(
        "--read-back",
        action="store_true",
        help="read the files back in after evicting them, for a fixed warm page cache state",
    )
    parser.add_argument(
        "--marker",
        type=Path,
        metavar="FILE",
        help="with --read-back, record the reset in this file and, when it exists, only reset the files that changed after it was written or that are no longer fully in the page cache",
    )
    parser.add_argument(
        "globs",
        nargs="+",
        metavar="GLOB",
        help="glob patterns to evict (`**` is recursive)",
    )
    args = parser.parse_args()
    if args.marker is not None and not args.read_back:
        parser.error("--marker requires --read-back")
    if args.read_back:
        recache(args.globs, args.marker)
    else:
        evict(args.globs)
