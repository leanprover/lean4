#!/usr/bin/env bash
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
cc -O2 -o $L/mf $S0/mf.c || exit 1
$L/mf 0 2048
$L/mf 1 262144
$L/mf 1 2048
$L/mf 1 64
$L/mf 2 262144
$L/mf 2 64
