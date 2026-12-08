module

meta import Lean.Data.NameTrie
meta import Lean.Data.PrefixTree

/-!
Regression test for #16299. `findLongestPrefix?` keeps the longest match when the lookup leaves the
trie at a node without a value. The environment relies on this to find declarations such as
`foo.go.match_1` that are added while elaborating a proof asynchronously, when another declaration
shares a longer prefix with them.
-/

open Lean

meta def trie : NameTrie Nat :=
  (({} : NameTrie Nat).insert `a 1).insert `a.b.c 2

#guard trie.findLongestPrefix? `a.b.x == some 1
#guard trie.findLongestPrefix? `a.b == some 1
#guard trie.findLongestPrefix? `a.x == some 1
#guard trie.findLongestPrefix? `a == some 1
#guard trie.findLongestPrefix? `a.b.c == some 2
#guard trie.findLongestPrefix? `a.b.c.d == some 2
#guard trie.findLongestPrefix? `b == none
#guard trie.findLongestPrefix? .anonymous == none

meta def trie' : PrefixTree Nat Nat compare :=
  ((PrefixTree.empty.insert [1] 1).insert [1, 2, 3] 2).insert [] 0

#guard trie'.findLongestPrefix? [1, 2, 4] == some 1
#guard trie'.findLongestPrefix? [1, 2, 3, 4] == some 2
#guard trie'.findLongestPrefix? [2] == some 0

theorem foo (n : Nat) : True := go n
where
  go : Nat → True
    | 0 => trivial
    | n + 1 => go n

theorem foo.go.other : True := trivial

#guard_msgs (drop info) in
#check @foo.go.match_1
