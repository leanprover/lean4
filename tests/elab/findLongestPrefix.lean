import Lean.Data.NameTrie

/-!
`findLongestPrefix?` returns the value of the longest key that is a prefix of the given key, also when
the lookup leaves the trie below a node without a value.
-/

open Lean

def trie : NameTrie Nat :=
  (({} : NameTrie Nat).insert `a 1).insert `a.b.c 2

#guard trie.findLongestPrefix? `a.b.x == some 1
#guard trie.findLongestPrefix? `a.b == some 1
#guard trie.findLongestPrefix? `a.x == some 1
#guard trie.findLongestPrefix? `a == some 1
#guard trie.findLongestPrefix? `a.b.c == some 2
#guard trie.findLongestPrefix? `a.b.c.d == some 2
#guard trie.findLongestPrefix? `b == none
#guard trie.findLongestPrefix? .anonymous == none

def trie' : PrefixTree Nat Nat compare :=
  ((PrefixTree.empty.insert [1] 1).insert [1, 2, 3] 2).insert [] 0

#guard trie'.findLongestPrefix? [1, 2, 4] == some 1
#guard trie'.findLongestPrefix? [1, 2, 3, 4] == some 2
#guard trie'.findLongestPrefix? [2] == some 0
