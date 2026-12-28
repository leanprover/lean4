#!/usr/bin/env bash
# Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Leonardo de Moura
#
# Collect LLVM profiles with an instrumented stage 2 compiler. See COMPILER.md
# for the build flags. Local profile names include the absolute checkout path.

set -euo pipefail
if [[ $# != 3 ]]; then
    echo "Usage: $0 INSTRUMENTED_CHECKOUT OPTIMIZED_CHECKOUT NEW_OUTPUT_DIR" >&2
    exit 1
fi

source_root=$(realpath "$1")
target_root=$(realpath "$2")
export LEAN_SYSROOT="$source_root/build/release/stage1"
export PATH="$LEAN_SYSROOT/bin:$PATH"
export LEAN_PATH="$LEAN_SYSROOT/lib/lean"
export LEAN_NUM_THREADS=4

# Keep raw counters from previous training runs out of every merge.
mkdir "$3"
output=$(realpath "$3")
cd "$source_root/src"

train_modules() (
    local group="$output/$1" module
    shift
    mkdir "$group"
    export LLVM_PROFILE_FILE="$group/%m.profraw"
    "$LEAN_SYSROOT/bin/lean" --version
    for module in "$@"; do
        echo "Training on $module"
        mkdir -p "$group/$(dirname "$module")"
        if ! "$LEAN_SYSROOT/bin/lean" "$module.lean" --setup "$LEAN_SYSROOT/lib/temp/$module.setup.json" \
            -o "$group/$module.olean" -i "$group/$module.ilean" -c "$group/$module.c" \
            >> "$group/train.log" 2>&1; then
            tail -20 "$group/train.log" >&2
            exit 1
        fi
    done
)

train_modules base \
    Lean/Meta/ExprDefEq Lean/Meta/Basic Lean/Meta/Tactic/Simp/Main Lean/Parser/Extension \
    Lean/Elab/Term Lean/Elab/Command Lean/Elab/Tactic/Basic Lean/Environment \
    Lean/Compiler/LCNF/EmitC Init/Data/List/Lemmas Init/Data/Array/Lemmas \
    Std/Data/DHashMap/Lemmas Lean/Meta/SynthInstance Lean/Meta/WHNF
llvm-profdata merge -output="$output/base/train.profdata" "$output/base"/*.profraw

train_modules broad \
    Std/Data/TreeMap/Lemmas Std/Data/ExtTreeSet/Lemmas Init/Data/Array/Erase \
    Init/Data/Range/Polymorphic/Lemmas Init/Data/Nat/Lemmas Lean Lean/Elab/Tactic \
    Lean/Elab/Tactic/Grind/Main Lean/Meta/Tactic/Grind/Main Lean/Meta/Tactic/Simp/Rewrite \
    Lean/Elab/Tactic/Simp
llvm-profdata merge -output="$output/broad/train.profdata" "$output/broad"/*.profraw \
    "$output/base/train.profdata"

train_modules proofs \
    Init/Data/BitVec/Lemmas Init/Data/Int/DivMod/Lemmas Init/Data/Vector/Lemmas \
    Init/Data/Rat/Lemmas Init/Data/UInt/Lemmas Init/Data/Range/Polymorphic/IntLemmas \
    Init/Data/Option/Lemmas Std/Data/ExtDHashMap/Lemmas Std/Data/DTreeMap/Internal/Lemmas \
    Std/Data/DTreeMap/Raw/Lemmas Std/Data/HashMap/Lemmas Std/Data/TreeSet/Lemmas
llvm-profdata merge -output="$output/proofs/proofs.profdata" "$output/proofs"/*.profraw

train_modules extra \
    Init/Data/Bool Init/Data/Int/Gcd Init/SimpLemmas Init/Data/Ord/Basic \
    Init/Data/Slice/Array/Lemmas Init/Data/Int/Lemmas Init/Sym/Lemmas Init/Data/Array/Find \
    Init/Data/String/Lemmas/Order Init/Data/String/Lemmas/FindPos Init/Data/Array/Attach \
    Init/Data/String/Lemmas/Pattern/TakeDrop/Pred Init/Data/Nat/Gcd \
    Init/Data/ByteArray/Wide/Lemmas Init/Control/Lawful/Instances Init/Data/Option/Attach \
    Init/Data/List/Erase Init/Data/Slice/List/Lemmas Init/Data/Vector/Attach \
    Init/Data/List/Perm Init/Data/List/ToArray Init/Grind/Lemmas Init/Data/List/MinMaxIdx \
    Init/Data/List/MinMaxOn Init/Data/String/Defs Init/Data/ByteArray/Lemmas \
    Init/Data/List/Nat/TakeDrop Init/Omega/IntList Std/Do/SPred/DerivedLaws \
    Std/Tactic/BVDecide/Normalize/BitVec Std/Do/WP/SimpLemmas \
    Std/Tactic/BVDecide/Normalize/Bool Std/Internal/Sat/CNF/Basic \
    Std/Data/DHashMap/Internal/Model Std/Internal/Order/Lemmas Std/Internal/Order/Product \
    Std/Data/DHashMap/Internal/Raw Std/Internal/Order/OfProp \
    Std/Data/Iterators/Lemmas/Producers/Range Std/Data/String/ToNat Std/Internal/Sat/CNF/Sat \
    Std/Internal/Order/PredTrans Std/Data/Iterators/Lemmas/Equivalence/HetT \
    Lean/Meta/Tactic/Grind/Attr Lean/Meta/Tactic/Grind/Arith/Linear/Proof Lean/DefEqAttrib \
    Lean/Meta/Eqns Lean/Elab/Tactic/Ext
llvm-profdata merge -output="$output/extra/proofs.profdata" "$output/extra"/*.profraw

llvm-profdata merge -output="$output/combined.profdata" \
    --weighted-input="4,$output/extra/proofs.profdata" \
    "$output/proofs/proofs.profdata" "$output/broad/train.profdata"

llvm-profdata show --all-functions "$output/combined.profdata" |
    awk -v old="$source_root/" -v new="$target_root/" '
        index($1, old) == 1 && NF == 1 && /:$/ {
            key = substr($1, 1, length($1) - 1)
            print key, new substr(key, length(old) + 1)
        }' > "$output/paths.map"
if [[ ! -s "$output/paths.map" ]]; then
    echo "No local profile names matched $source_root" >&2
    exit 1
fi
llvm-profdata merge --remapping-file="$output/paths.map" \
    -output="$output/train.profdata" "$output/combined.profdata"
echo "Profile ready at $output/train.profdata"
