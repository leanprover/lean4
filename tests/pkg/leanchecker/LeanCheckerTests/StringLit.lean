-- Test: string literal reduction needs `String`, `ByteArray` and `UInt8.ofNat`
--
-- The kernel reduces the bytes of a string literal to a byte array literal, and its data to
-- `Array.mk [UInt8.ofNat n, ...]`, but `t1` does not refer to these constants syntactically.
-- `replay` must still add them before checking `t1`.

theorem t1 : "abc" ++ "def" = "abcdef" := by decide

theorem triv : True :=
  have _h : "abc" ++ "def" = "abcdef" := t1
  True.intro
