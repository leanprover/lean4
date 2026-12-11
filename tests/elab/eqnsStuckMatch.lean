/-!
Equation lemmas of definitions by `match` on literals. When every discriminant that the patterns
test is a variable, the `match` cannot be reduced, and the equation compiler does not try to. When
every one is a literal, it rewrites the `match` with a congruence equation. Each attempt to reduce
traverses all the alternatives: with 168 `String` alternatives, the attempts used to hit the
recursion depth limit (#16313).
-/

def onStr : String → Nat
  | "registered_name_0" => 0
  | "registered_name_1" => 1
  | "registered_name_2" => 2
  | "registered_name_3" => 3
  | "registered_name_4" => 4
  | "registered_name_5" => 5
  | "registered_name_6" => 6
  | "registered_name_7" => 7
  | "registered_name_8" => 8
  | "registered_name_9" => 9
  | "registered_name_10" => 10
  | "registered_name_11" => 11
  | "registered_name_12" => 12
  | "registered_name_13" => 13
  | "registered_name_14" => 14
  | "registered_name_15" => 15
  | "registered_name_16" => 16
  | "registered_name_17" => 17
  | "registered_name_18" => 18
  | "registered_name_19" => 19
  | "registered_name_20" => 20
  | "registered_name_21" => 21
  | "registered_name_22" => 22
  | "registered_name_23" => 23
  | "registered_name_24" => 24
  | "registered_name_25" => 25
  | "registered_name_26" => 26
  | "registered_name_27" => 27
  | "registered_name_28" => 28
  | "registered_name_29" => 29
  | "registered_name_30" => 30
  | "registered_name_31" => 31
  | "registered_name_32" => 32
  | "registered_name_33" => 33
  | "registered_name_34" => 34
  | "registered_name_35" => 35
  | "registered_name_36" => 36
  | "registered_name_37" => 37
  | "registered_name_38" => 38
  | "registered_name_39" => 39
  | "registered_name_40" => 40
  | "registered_name_41" => 41
  | "registered_name_42" => 42
  | "registered_name_43" => 43
  | "registered_name_44" => 44
  | "registered_name_45" => 45
  | "registered_name_46" => 46
  | "registered_name_47" => 47
  | "registered_name_48" => 48
  | "registered_name_49" => 49
  | "registered_name_50" => 50
  | "registered_name_51" => 51
  | "registered_name_52" => 52
  | "registered_name_53" => 53
  | "registered_name_54" => 54
  | "registered_name_55" => 55
  | "registered_name_56" => 56
  | "registered_name_57" => 57
  | "registered_name_58" => 58
  | "registered_name_59" => 59
  | "registered_name_60" => 60
  | "registered_name_61" => 61
  | "registered_name_62" => 62
  | "registered_name_63" => 63
  | "registered_name_64" => 64
  | "registered_name_65" => 65
  | "registered_name_66" => 66
  | "registered_name_67" => 67
  | "registered_name_68" => 68
  | "registered_name_69" => 69
  | "registered_name_70" => 70
  | "registered_name_71" => 71
  | "registered_name_72" => 72
  | "registered_name_73" => 73
  | "registered_name_74" => 74
  | "registered_name_75" => 75
  | "registered_name_76" => 76
  | "registered_name_77" => 77
  | "registered_name_78" => 78
  | "registered_name_79" => 79
  | "registered_name_80" => 80
  | "registered_name_81" => 81
  | "registered_name_82" => 82
  | "registered_name_83" => 83
  | "registered_name_84" => 84
  | "registered_name_85" => 85
  | "registered_name_86" => 86
  | "registered_name_87" => 87
  | "registered_name_88" => 88
  | "registered_name_89" => 89
  | "registered_name_90" => 90
  | "registered_name_91" => 91
  | "registered_name_92" => 92
  | "registered_name_93" => 93
  | "registered_name_94" => 94
  | "registered_name_95" => 95
  | "registered_name_96" => 96
  | "registered_name_97" => 97
  | "registered_name_98" => 98
  | "registered_name_99" => 99
  | "registered_name_100" => 100
  | "registered_name_101" => 101
  | "registered_name_102" => 102
  | "registered_name_103" => 103
  | "registered_name_104" => 104
  | "registered_name_105" => 105
  | "registered_name_106" => 106
  | "registered_name_107" => 107
  | "registered_name_108" => 108
  | "registered_name_109" => 109
  | "registered_name_110" => 110
  | "registered_name_111" => 111
  | "registered_name_112" => 112
  | "registered_name_113" => 113
  | "registered_name_114" => 114
  | "registered_name_115" => 115
  | "registered_name_116" => 116
  | "registered_name_117" => 117
  | "registered_name_118" => 118
  | "registered_name_119" => 119
  | "registered_name_120" => 120
  | "registered_name_121" => 121
  | "registered_name_122" => 122
  | "registered_name_123" => 123
  | "registered_name_124" => 124
  | "registered_name_125" => 125
  | "registered_name_126" => 126
  | "registered_name_127" => 127
  | "registered_name_128" => 128
  | "registered_name_129" => 129
  | "registered_name_130" => 130
  | "registered_name_131" => 131
  | "registered_name_132" => 132
  | "registered_name_133" => 133
  | "registered_name_134" => 134
  | "registered_name_135" => 135
  | "registered_name_136" => 136
  | "registered_name_137" => 137
  | "registered_name_138" => 138
  | "registered_name_139" => 139
  | "registered_name_140" => 140
  | "registered_name_141" => 141
  | "registered_name_142" => 142
  | "registered_name_143" => 143
  | "registered_name_144" => 144
  | "registered_name_145" => 145
  | "registered_name_146" => 146
  | "registered_name_147" => 147
  | "registered_name_148" => 148
  | "registered_name_149" => 149
  | "registered_name_150" => 150
  | "registered_name_151" => 151
  | "registered_name_152" => 152
  | "registered_name_153" => 153
  | "registered_name_154" => 154
  | "registered_name_155" => 155
  | "registered_name_156" => 156
  | "registered_name_157" => 157
  | "registered_name_158" => 158
  | "registered_name_159" => 159
  | "registered_name_160" => 160
  | "registered_name_161" => 161
  | "registered_name_162" => 162
  | "registered_name_163" => 163
  | "registered_name_164" => 164
  | "registered_name_165" => 165
  | "registered_name_166" => 166
  | "registered_name_167" => 167
  | _ => 168

/-- info: onStr.eq_1 : onStr "registered_name_0" = 0 -/
#guard_msgs in
#check onStr.eq_1

/-- info: onStr.eq_168 : onStr "registered_name_167" = 167 -/
#guard_msgs in
#check onStr.eq_168

-- The equation of the last alternative has one hypothesis for each of the other alternatives.
example := @onStr.eq_169

/-! A discriminant that is not tested next to the one matched against literals. -/

def onStrNat : String → Nat → Nat
  | "registered_name_0", n => n + 0
  | "registered_name_1", n => n + 1
  | "registered_name_2", n => n + 2
  | "registered_name_3", n => n + 3
  | "registered_name_4", n => n + 4
  | "registered_name_5", n => n + 5
  | "registered_name_6", n => n + 6
  | "registered_name_7", n => n + 7
  | "registered_name_8", n => n + 8
  | "registered_name_9", n => n + 9
  | "registered_name_10", n => n + 10
  | "registered_name_11", n => n + 11
  | "registered_name_12", n => n + 12
  | "registered_name_13", n => n + 13
  | "registered_name_14", n => n + 14
  | "registered_name_15", n => n + 15
  | "registered_name_16", n => n + 16
  | "registered_name_17", n => n + 17
  | "registered_name_18", n => n + 18
  | "registered_name_19", n => n + 19
  | "registered_name_20", n => n + 20
  | "registered_name_21", n => n + 21
  | "registered_name_22", n => n + 22
  | "registered_name_23", n => n + 23
  | "registered_name_24", n => n + 24
  | "registered_name_25", n => n + 25
  | "registered_name_26", n => n + 26
  | "registered_name_27", n => n + 27
  | "registered_name_28", n => n + 28
  | "registered_name_29", n => n + 29
  | "registered_name_30", n => n + 30
  | "registered_name_31", n => n + 31
  | "registered_name_32", n => n + 32
  | "registered_name_33", n => n + 33
  | "registered_name_34", n => n + 34
  | "registered_name_35", n => n + 35
  | "registered_name_36", n => n + 36
  | "registered_name_37", n => n + 37
  | "registered_name_38", n => n + 38
  | "registered_name_39", n => n + 39
  | "registered_name_40", n => n + 40
  | "registered_name_41", n => n + 41
  | "registered_name_42", n => n + 42
  | "registered_name_43", n => n + 43
  | "registered_name_44", n => n + 44
  | "registered_name_45", n => n + 45
  | "registered_name_46", n => n + 46
  | "registered_name_47", n => n + 47
  | "registered_name_48", n => n + 48
  | "registered_name_49", n => n + 49
  | "registered_name_50", n => n + 50
  | "registered_name_51", n => n + 51
  | "registered_name_52", n => n + 52
  | "registered_name_53", n => n + 53
  | "registered_name_54", n => n + 54
  | "registered_name_55", n => n + 55
  | "registered_name_56", n => n + 56
  | "registered_name_57", n => n + 57
  | "registered_name_58", n => n + 58
  | "registered_name_59", n => n + 59
  | "registered_name_60", n => n + 60
  | "registered_name_61", n => n + 61
  | "registered_name_62", n => n + 62
  | "registered_name_63", n => n + 63
  | "registered_name_64", n => n + 64
  | "registered_name_65", n => n + 65
  | "registered_name_66", n => n + 66
  | "registered_name_67", n => n + 67
  | "registered_name_68", n => n + 68
  | "registered_name_69", n => n + 69
  | "registered_name_70", n => n + 70
  | "registered_name_71", n => n + 71
  | "registered_name_72", n => n + 72
  | "registered_name_73", n => n + 73
  | "registered_name_74", n => n + 74
  | "registered_name_75", n => n + 75
  | "registered_name_76", n => n + 76
  | "registered_name_77", n => n + 77
  | "registered_name_78", n => n + 78
  | "registered_name_79", n => n + 79
  | "registered_name_80", n => n + 80
  | "registered_name_81", n => n + 81
  | "registered_name_82", n => n + 82
  | "registered_name_83", n => n + 83
  | "registered_name_84", n => n + 84
  | "registered_name_85", n => n + 85
  | "registered_name_86", n => n + 86
  | "registered_name_87", n => n + 87
  | "registered_name_88", n => n + 88
  | "registered_name_89", n => n + 89
  | "registered_name_90", n => n + 90
  | "registered_name_91", n => n + 91
  | "registered_name_92", n => n + 92
  | "registered_name_93", n => n + 93
  | "registered_name_94", n => n + 94
  | "registered_name_95", n => n + 95
  | "registered_name_96", n => n + 96
  | "registered_name_97", n => n + 97
  | "registered_name_98", n => n + 98
  | "registered_name_99", n => n + 99
  | "registered_name_100", n => n + 100
  | "registered_name_101", n => n + 101
  | "registered_name_102", n => n + 102
  | "registered_name_103", n => n + 103
  | "registered_name_104", n => n + 104
  | "registered_name_105", n => n + 105
  | "registered_name_106", n => n + 106
  | "registered_name_107", n => n + 107
  | "registered_name_108", n => n + 108
  | "registered_name_109", n => n + 109
  | "registered_name_110", n => n + 110
  | "registered_name_111", n => n + 111
  | "registered_name_112", n => n + 112
  | "registered_name_113", n => n + 113
  | "registered_name_114", n => n + 114
  | "registered_name_115", n => n + 115
  | "registered_name_116", n => n + 116
  | "registered_name_117", n => n + 117
  | "registered_name_118", n => n + 118
  | "registered_name_119", n => n + 119
  | "registered_name_120", n => n + 120
  | "registered_name_121", n => n + 121
  | "registered_name_122", n => n + 122
  | "registered_name_123", n => n + 123
  | "registered_name_124", n => n + 124
  | "registered_name_125", n => n + 125
  | "registered_name_126", n => n + 126
  | "registered_name_127", n => n + 127
  | "registered_name_128", n => n + 128
  | "registered_name_129", n => n + 129
  | "registered_name_130", n => n + 130
  | "registered_name_131", n => n + 131
  | "registered_name_132", n => n + 132
  | "registered_name_133", n => n + 133
  | "registered_name_134", n => n + 134
  | "registered_name_135", n => n + 135
  | "registered_name_136", n => n + 136
  | "registered_name_137", n => n + 137
  | "registered_name_138", n => n + 138
  | "registered_name_139", n => n + 139
  | "registered_name_140", n => n + 140
  | "registered_name_141", n => n + 141
  | "registered_name_142", n => n + 142
  | "registered_name_143", n => n + 143
  | "registered_name_144", n => n + 144
  | "registered_name_145", n => n + 145
  | "registered_name_146", n => n + 146
  | "registered_name_147", n => n + 147
  | "registered_name_148", n => n + 148
  | "registered_name_149", n => n + 149
  | "registered_name_150", n => n + 150
  | "registered_name_151", n => n + 151
  | "registered_name_152", n => n + 152
  | "registered_name_153", n => n + 153
  | "registered_name_154", n => n + 154
  | "registered_name_155", n => n + 155
  | "registered_name_156", n => n + 156
  | "registered_name_157", n => n + 157
  | "registered_name_158", n => n + 158
  | "registered_name_159", n => n + 159
  | "registered_name_160", n => n + 160
  | "registered_name_161", n => n + 161
  | "registered_name_162", n => n + 162
  | "registered_name_163", n => n + 163
  | "registered_name_164", n => n + 164
  | "registered_name_165", n => n + 165
  | "registered_name_166", n => n + 166
  | "registered_name_167", n => n + 167
  | _, _ => 168

/-- info: onStrNat.eq_1 (x✝ : Nat) : onStrNat "registered_name_0" x✝ = x✝ + 0 -/
#guard_msgs in
#check onStrNat.eq_1

/-- info: onStrNat.eq_168 (x✝ : Nat) : onStrNat "registered_name_167" x✝ = x✝ + 167 -/
#guard_msgs in
#check onStrNat.eq_168

/-! A `match` that is not the whole left-hand side of the goal when the equations are proved. -/

def onStrAdd (s : String) (n : Nat) : Nat :=
  (match s with
    | "registered_name_0" => 0
    | "registered_name_1" => 1
    | "registered_name_2" => 2
    | "registered_name_3" => 3
    | "registered_name_4" => 4
    | "registered_name_5" => 5
    | "registered_name_6" => 6
    | "registered_name_7" => 7
    | "registered_name_8" => 8
    | "registered_name_9" => 9
    | "registered_name_10" => 10
    | "registered_name_11" => 11
    | "registered_name_12" => 12
    | "registered_name_13" => 13
    | "registered_name_14" => 14
    | "registered_name_15" => 15
    | "registered_name_16" => 16
    | "registered_name_17" => 17
    | "registered_name_18" => 18
    | "registered_name_19" => 19
    | "registered_name_20" => 20
    | "registered_name_21" => 21
    | "registered_name_22" => 22
    | "registered_name_23" => 23
    | "registered_name_24" => 24
    | "registered_name_25" => 25
    | "registered_name_26" => 26
    | "registered_name_27" => 27
    | "registered_name_28" => 28
    | "registered_name_29" => 29
    | "registered_name_30" => 30
    | "registered_name_31" => 31
    | "registered_name_32" => 32
    | "registered_name_33" => 33
    | "registered_name_34" => 34
    | "registered_name_35" => 35
    | "registered_name_36" => 36
    | "registered_name_37" => 37
    | "registered_name_38" => 38
    | "registered_name_39" => 39
    | "registered_name_40" => 40
    | "registered_name_41" => 41
    | "registered_name_42" => 42
    | "registered_name_43" => 43
    | "registered_name_44" => 44
    | "registered_name_45" => 45
    | "registered_name_46" => 46
    | "registered_name_47" => 47
    | "registered_name_48" => 48
    | "registered_name_49" => 49
    | "registered_name_50" => 50
    | "registered_name_51" => 51
    | "registered_name_52" => 52
    | "registered_name_53" => 53
    | "registered_name_54" => 54
    | "registered_name_55" => 55
    | "registered_name_56" => 56
    | "registered_name_57" => 57
    | "registered_name_58" => 58
    | "registered_name_59" => 59
    | "registered_name_60" => 60
    | "registered_name_61" => 61
    | "registered_name_62" => 62
    | "registered_name_63" => 63
    | "registered_name_64" => 64
    | "registered_name_65" => 65
    | "registered_name_66" => 66
    | "registered_name_67" => 67
    | "registered_name_68" => 68
    | "registered_name_69" => 69
    | "registered_name_70" => 70
    | "registered_name_71" => 71
    | "registered_name_72" => 72
    | "registered_name_73" => 73
    | "registered_name_74" => 74
    | "registered_name_75" => 75
    | "registered_name_76" => 76
    | "registered_name_77" => 77
    | "registered_name_78" => 78
    | "registered_name_79" => 79
    | "registered_name_80" => 80
    | "registered_name_81" => 81
    | "registered_name_82" => 82
    | "registered_name_83" => 83
    | "registered_name_84" => 84
    | "registered_name_85" => 85
    | "registered_name_86" => 86
    | "registered_name_87" => 87
    | "registered_name_88" => 88
    | "registered_name_89" => 89
    | "registered_name_90" => 90
    | "registered_name_91" => 91
    | "registered_name_92" => 92
    | "registered_name_93" => 93
    | "registered_name_94" => 94
    | "registered_name_95" => 95
    | "registered_name_96" => 96
    | "registered_name_97" => 97
    | "registered_name_98" => 98
    | "registered_name_99" => 99
    | "registered_name_100" => 100
    | "registered_name_101" => 101
    | "registered_name_102" => 102
    | "registered_name_103" => 103
    | "registered_name_104" => 104
    | "registered_name_105" => 105
    | "registered_name_106" => 106
    | "registered_name_107" => 107
    | "registered_name_108" => 108
    | "registered_name_109" => 109
    | "registered_name_110" => 110
    | "registered_name_111" => 111
    | "registered_name_112" => 112
    | "registered_name_113" => 113
    | "registered_name_114" => 114
    | "registered_name_115" => 115
    | "registered_name_116" => 116
    | "registered_name_117" => 117
    | "registered_name_118" => 118
    | "registered_name_119" => 119
    | "registered_name_120" => 120
    | "registered_name_121" => 121
    | "registered_name_122" => 122
    | "registered_name_123" => 123
    | "registered_name_124" => 124
    | "registered_name_125" => 125
    | "registered_name_126" => 126
    | "registered_name_127" => 127
    | "registered_name_128" => 128
    | "registered_name_129" => 129
    | "registered_name_130" => 130
    | "registered_name_131" => 131
    | "registered_name_132" => 132
    | "registered_name_133" => 133
    | "registered_name_134" => 134
    | "registered_name_135" => 135
    | "registered_name_136" => 136
    | "registered_name_137" => 137
    | "registered_name_138" => 138
    | "registered_name_139" => 139
    | "registered_name_140" => 140
    | "registered_name_141" => 141
    | "registered_name_142" => 142
    | "registered_name_143" => 143
    | "registered_name_144" => 144
    | "registered_name_145" => 145
    | "registered_name_146" => 146
    | "registered_name_147" => 147
    | "registered_name_148" => 148
    | "registered_name_149" => 149
    | "registered_name_150" => 150
    | "registered_name_151" => 151
    | "registered_name_152" => 152
    | "registered_name_153" => 153
    | "registered_name_154" => 154
    | "registered_name_155" => 155
    | "registered_name_156" => 156
    | "registered_name_157" => 157
    | "registered_name_158" => 158
    | "registered_name_159" => 159
    | "registered_name_160" => 160
    | "registered_name_161" => 161
    | "registered_name_162" => 162
    | "registered_name_163" => 163
    | "registered_name_164" => 164
    | "registered_name_165" => 165
    | "registered_name_166" => 166
    | "registered_name_167" => 167
    | _ => 1000) + n

example := @onStrAdd.eq_1
example := @onStrAdd.eq_169

/-! The patterns below are tests on the discriminant, each with a different kind of literal. -/

def onChar (c : Char) (n : Nat) : Nat :=
  match c with
  | 'a' => n
  | 'b' => n + 1
  | _ => 0

/--
info: equations:
@[backward_defeq] theorem onChar.eq_1 : ∀ (n : Nat), onChar 'a' n = n
@[backward_defeq] theorem onChar.eq_2 : ∀ (n : Nat), onChar 'b' n = n + 1
theorem onChar.eq_3 : ∀ (c : Char) (n : Nat), (c = 'a' → False) → (c = 'b' → False) → onChar c n = 0
-/
#guard_msgs in
#print equations onChar

def onInt : Int → Nat
  | 5 => 1
  | -3 => 2
  | _ => 0

/--
info: equations:
@[backward_defeq] theorem onInt.eq_1 : onInt 5 = 1
@[backward_defeq] theorem onInt.eq_2 : onInt (-3) = 2
theorem onInt.eq_3 : ∀ (x : Int), (x = 5 → False) → (x = -3 → False) → onInt x = 0
-/
#guard_msgs in
#print equations onInt

def onFin : Fin 5 → Nat
  | 3 => 1
  | _ => 0

/--
info: equations:
@[backward_defeq] theorem onFin.eq_1 : onFin 3 = 1
theorem onFin.eq_2 : ∀ (x : Fin 5), (x = 3 → False) → onFin x = 0
-/
#guard_msgs in
#print equations onFin

def onUInt8 : UInt8 → Nat
  | 3 => 1
  | _ => 0

/--
info: equations:
@[backward_defeq] theorem onUInt8.eq_1 : onUInt8 3 = 1
theorem onUInt8.eq_2 : ∀ (x : UInt8), (x = 3 → False) → onUInt8 x = 0
-/
#guard_msgs in
#print equations onUInt8

def onBitVec : BitVec 8 → Nat
  | 3#8 => 1
  | _ => 0

/--
info: equations:
@[backward_defeq] theorem onBitVec.eq_1 : onBitVec 3#8 = 1
theorem onBitVec.eq_2 : ∀ (x : BitVec 8), (x = 3#8 → False) → onBitVec x = 0
-/
#guard_msgs in
#print equations onBitVec

def onPair : Nat × String → Nat
  | (a, "b") => a
  | (0, _) => 1
  | _ => 0

/--
info: equations:
theorem onPair.eq_1 : ∀ (a : Nat), onPair (a, "b") = a
theorem onPair.eq_2 : ∀ (snd : String), (snd = "b" → False) → onPair (0, snd) = 1
theorem onPair.eq_3 : ∀ (x : Nat × String),
  (∀ (a : Nat), x = (a, "b") → False) → (∀ (snd : String), x = (0, snd) → False) → onPair x = 0
-/
#guard_msgs in
#print equations onPair

def onNamed : Option Nat → Nat
  | y@(some 0) => y.getD 1
  | some (n + 2) => n
  | _ => 0

/--
info: equations:
@[backward_defeq] theorem onNamed.eq_1 : onNamed (some 0) = (some Nat.zero).getD 1
@[backward_defeq] theorem onNamed.eq_2 : ∀ (n : Nat), onNamed (some n.succ.succ) = n
theorem onNamed.eq_3 : ∀ (x : Option Nat),
  (x = some 0 → False) → (∀ (n : Nat), x = some n.succ.succ → False) → onNamed x = 0
-/
#guard_msgs in
#print equations onNamed

/-! A discriminant with a value, and one that is not a variable: the `match` can be reduced. -/

def onLet (s : String) : Nat :=
  let o := some 0
  match o, s with
  | some 0, "a" => 1
  | some _, "c" => 2
  | _, _ => 3

/--
info: equations:
theorem onLet.eq_1 : onLet "a" = 1
theorem onLet.eq_2 : onLet "c" = 2
theorem onLet.eq_3 : ∀ (s_1 : String), (s_1 = "a" → False) → (s_1 = "c" → False) → onLet s_1 = 3
-/
#guard_msgs in
#print equations onLet

def onCtor (x : Nat) (s : String) : Nat :=
  match s, some x with
  | "a", some 0 => 1
  | _, some (n + 1) => n
  | _, _ => 0

/--
info: equations:
theorem onCtor.eq_1 : onCtor 0 "a" = 1
theorem onCtor.eq_2 : ∀ (s_1 : String) (n : Nat), onCtor n.succ s_1 = n
theorem onCtor.eq_3 : ∀ (x : Nat) (s_1 : String),
  (∀ (n : Nat), some x = some n.succ → False) → (s_1 = "a" → some x = some 0 → False) → onCtor x s_1 = 0
-/
#guard_msgs in
#print equations onCtor

/-! Patterns that every value matches: the `match` reduces even if the discriminant is a variable. -/

def onStruct (p : Nat × Nat) (s : String) : Nat :=
  match p, s with
  | (a, b), "x" => a + b
  | (a, _), _ => a

/--
info: equations:
theorem onStruct.eq_1 : ∀ (a b : Nat), onStruct (a, b) "x" = a + b
theorem onStruct.eq_2 : ∀ (s : String) (a snd : Nat), (s = "x" → False) → onStruct (a, snd) s = a
-/
#guard_msgs in
#print equations onStruct

def onVars (p : Nat × Nat) (u : Unit) : Nat :=
  match p, u with
  | (a, b), () => a + b

/--
info: equations:
@[backward_defeq] theorem onVars.eq_1 : ∀ (a b : Nat), onVars (a, b) PUnit.unit = a + b
-/
#guard_msgs in
#print equations onVars

/-! Inaccessible patterns. -/

inductive Single : Nat → Type where
  | mk : Single 5

def onInaccessible (c : Char) (n : Nat) (s : Single n) : Nat :=
  match c, n, s with
  | 'a', .(5), .mk => 1
  | _, .(5), .mk => 2

/--
info: equations:
@[backward_defeq] theorem onInaccessible.eq_1 : onInaccessible 'a' 5 Single.mk = 1
theorem onInaccessible.eq_2 : ∀ (c : Char), (c = 'a' → False) → onInaccessible c 5 Single.mk = 2
-/
#guard_msgs in
#print equations onInaccessible

def onRfl (n : Nat) (h : 5 = n) (k : Nat) : Nat :=
  match n, h, k with
  | .(5), rfl, 0 => 1
  | .(5), rfl, _ + 1 => 2

/--
info: equations:
@[backward_defeq] theorem onRfl.eq_1 : onRfl 5 ⋯ 0 = 1
@[backward_defeq] theorem onRfl.eq_2 : ∀ (n_2 : Nat), onRfl 5 ⋯ n_2.succ = 2
-/
#guard_msgs in
#print equations onRfl

/-! Recursive definitions. -/

def recLit : Nat → String → Nat
  | 0, _ => 0
  | n + 1, "a" => recLit n "b"
  | n + 1, _ => recLit n "a" + 1

/--
info: equations:
@[backward_defeq] theorem recLit.eq_1 : ∀ (x : String), recLit 0 x = 0
theorem recLit.eq_2 : ∀ (n : Nat), recLit n.succ "a" = recLit n "b"
theorem recLit.eq_3 : ∀ (x : String) (n : Nat), (x = "a" → False) → recLit n.succ x = recLit n "a" + 1
-/
#guard_msgs in
#print equations recLit

/-!
The `match` applications below can be reduced although `s` is a variable matched against a
literal: another discriminant decides the alternative. They must not be classified as stuck.
-/

def ctorDecides (s : String) : Nat :=
  match (none : Option Nat), s with
  | some _, "a" => 1
  | _, _ => 2

/--
info: equations:
@[backward_defeq] theorem ctorDecides.eq_1 : ∀ (s : String), ctorDecides s = 2
-/
#guard_msgs in
#print equations ctorDecides

def fieldDecides (n : Nat) (s : String) : Nat :=
  match (false, n), s with
  | (true, _), "x" => 1
  | _, _ => 2

/--
info: equations:
@[backward_defeq] theorem fieldDecides.eq_1 : ∀ (n : Nat) (s : String), fieldDecides n s = 2
-/
#guard_msgs in
#print equations fieldDecides

def haveDecides (s : String) : Nat :=
  have o : Option Nat := none
  match o, s with
  | some _, "x" => 1
  | _, _ => 2

/--
info: equations:
@[backward_defeq] theorem haveDecides.eq_1 : ∀ (s : String), haveDecides s = 2
-/
#guard_msgs in
#print equations haveDecides

def letDecides (s : String) : Nat :=
  let o : Option Nat := none
  match o, s with
  | some _, "x" => 1
  | _, _ => 2

/--
info: equations:
@[backward_defeq] theorem letDecides.eq_1 : ∀ (s : String), letDecides s = 2
-/
#guard_msgs in
#print equations letDecides

def namedDecides (s : String) : Nat :=
  match (none : Option String), s with
  | z@(some "a"), "x" => z.isSome.toNat
  | _, _ => 2

/--
info: equations:
@[backward_defeq] theorem namedDecides.eq_1 : ∀ (s : String), namedDecides s = 2
-/
#guard_msgs in
#print equations namedDecides

/-! A literal discriminant next to a constructor: the constructor decides the alternative. -/

def litAndCtor (n : Nat) : Nat :=
  match (none : Option Nat), "a" with
  | some _, "b" => n
  | _, _ => n + 1

/--
info: equations:
@[backward_defeq] theorem litAndCtor.eq_1 : ∀ (n : Nat), litAndCtor n = n + 1
-/
#guard_msgs in
#print equations litAndCtor

/-!
A `match` whose equations do not apply but that can be reduced: reducing unfolds the
`[match_pattern]` definition `wrap`, and rewriting with the equations does not. The proof reduces
the outer `match` before rewriting the inner one.
-/

@[match_pattern] def wrap (n : Nat) : Option Nat := some n

def onWrap (s : String) (n : Nat) : Nat :=
  match wrap n with
  | some x => match s with | "a" => x | _ => 0
  | none => 0

/--
info: theorem onWrap.eq_2 : ∀ (s : String) (n : Nat), (s = "a" → False) → onWrap s n = 0 :=
fun s n x_1 =>
  Eq.trans (onWrap.eq_def s n)
    (id
      (Eq.mpr (id (congrFun' (congrArg Eq (onWrap.match_1.eq_2 (fun s => Nat) s (fun _ => n) (fun x => 0) x_1)) 0))
        (Eq.refl 0)))
-/
#guard_msgs in
#print onWrap.eq_2
