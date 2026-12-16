-- Test: byte array literal reduction needs `ByteArray` and `UInt8.ofNat`
--
-- The kernel reduces the data of a byte array literal to `Array.mk [UInt8.ofNat n, ...]`, but `t`
-- and `u` do not refer to `UInt8.ofNat` syntactically. `replay` must still add it before checking
-- them.

theorem t : decide (b"ab" = b"ab") = true := rfl

theorem u : decide (b"ab" = b"ac") = false := rfl
