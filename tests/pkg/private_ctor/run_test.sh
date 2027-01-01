rm -rf .lake/build
lake build PrivateCtor PrivateCtor.NonModule private_ctor
capture ./.lake/build/bin/private_ctor
check_out_contains "[20, 218, 100, 1, 5, 12, 1, 5, 6, 5, 3, 2, 1, 22, 9, 3, 8, 8, 258, 0, 4, 14, 11, 1, 103, 4, 107, 8, 3, 17, 8, 4, 3, 5, 5, 14, 8, 6]"
