#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
/* Touches 256 MB, gives it back in chunks with the given advice, and touches it again.
   usage: mf <0 none | 1 MADV_FREE | 2 MADV_DONTNEED> <chunk KB> */
static long faults(void) { struct rusage r; getrusage(RUSAGE_SELF, &r); return r.ru_minflt; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static void touch(char * p, size_t n) { for (size_t i = 0; i < n; i += 4096) p[i] = 1; }
int main(int argc, char ** argv) {
    size_t n = 256u << 20; int adv = atoi(argv[1]); size_t chunk = (size_t)atol(argv[2]) << 10;
    char * p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    long f0 = faults(); double t0 = now(); touch(p, n);
    long f1 = faults(); double t1 = now();
    for (size_t o = 0; o < n; o += chunk) if (adv) madvise(p + o, chunk, adv == 1 ? MADV_FREE : MADV_DONTNEED);
    double t2 = now(); long f2 = faults(); touch(p, n); long f3 = faults(); double t3 = now();
    printf("advice %s in %zu KB chunks: first touch %ld faults %.0f ms; madvise %.0f ms; second touch %ld faults %.0f ms\n",
        adv == 1 ? "MADV_FREE" : adv == 2 ? "MADV_DONTNEED" : "none", chunk >> 10, f1 - f0, (t1 - t0) * 1e3, (t2 - t1) * 1e3, f3 - f2, (t3 - t2) * 1e3);
    return 0;
}
