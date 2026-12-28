leanc ${LEANC_OPTS-} -o alloc_header.produced alloc_header.c
run ./alloc_header.produced
leanc ${LEANC_OPTS-} -o nat_eq.produced nat_eq.c
run ./nat_eq.produced
