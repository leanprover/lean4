/-!
`decide` on `BitVec 8`: a 256-entry `Array UInt8` literal against a decision tree of `Nat.blt`.

From ProofLib/Arm64/FastExec/FastSimdPure.lean, `sbox_lookup_toNat`.
-/

set_option autoImplicit false

def aesSBoxTable : Array UInt8 := #[
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16
]

def fastAesSBoxByte (n : Nat) : Nat :=
  if Nat.blt n 128 then
    if Nat.blt n 64 then
      if Nat.blt n 32 then
        if Nat.blt n 16 then
          if Nat.blt n 8 then
            if Nat.blt n 4 then
              (if Nat.blt n 2 then (if Nat.blt n 1 then 0x63 else 0x7c) else (if Nat.blt n 3 then 0x77 else 0x7b))
            else
              (if Nat.blt n 6 then (if Nat.blt n 5 then 0xf2 else 0x6b) else (if Nat.blt n 7 then 0x6f else 0xc5))
          else
            if Nat.blt n 12 then
              (if Nat.blt n 10 then (if Nat.blt n 9 then 0x30 else 0x01) else (if Nat.blt n 11 then 0x67 else 0x2b))
            else
              (if Nat.blt n 14 then (if Nat.blt n 13 then 0xfe else 0xd7) else (if Nat.blt n 15 then 0xab else 0x76))
        else
          if Nat.blt n 24 then
            if Nat.blt n 20 then
              (if Nat.blt n 18 then (if Nat.blt n 17 then 0xca else 0x82) else (if Nat.blt n 19 then 0xc9 else 0x7d))
            else
              (if Nat.blt n 22 then (if Nat.blt n 21 then 0xfa else 0x59) else (if Nat.blt n 23 then 0x47 else 0xf0))
          else
            if Nat.blt n 28 then
              (if Nat.blt n 26 then (if Nat.blt n 25 then 0xad else 0xd4) else (if Nat.blt n 27 then 0xa2 else 0xaf))
            else
              (if Nat.blt n 30 then (if Nat.blt n 29 then 0x9c else 0xa4) else (if Nat.blt n 31 then 0x72 else 0xc0))
      else
        if Nat.blt n 48 then
          if Nat.blt n 40 then
            if Nat.blt n 36 then
              (if Nat.blt n 34 then (if Nat.blt n 33 then 0xb7 else 0xfd) else (if Nat.blt n 35 then 0x93 else 0x26))
            else
              (if Nat.blt n 38 then (if Nat.blt n 37 then 0x36 else 0x3f) else (if Nat.blt n 39 then 0xf7 else 0xcc))
          else
            if Nat.blt n 44 then
              (if Nat.blt n 42 then (if Nat.blt n 41 then 0x34 else 0xa5) else (if Nat.blt n 43 then 0xe5 else 0xf1))
            else
              (if Nat.blt n 46 then (if Nat.blt n 45 then 0x71 else 0xd8) else (if Nat.blt n 47 then 0x31 else 0x15))
        else
          if Nat.blt n 56 then
            if Nat.blt n 52 then
              (if Nat.blt n 50 then (if Nat.blt n 49 then 0x04 else 0xc7) else (if Nat.blt n 51 then 0x23 else 0xc3))
            else
              (if Nat.blt n 54 then (if Nat.blt n 53 then 0x18 else 0x96) else (if Nat.blt n 55 then 0x05 else 0x9a))
          else
            if Nat.blt n 60 then
              (if Nat.blt n 58 then (if Nat.blt n 57 then 0x07 else 0x12) else (if Nat.blt n 59 then 0x80 else 0xe2))
            else
              (if Nat.blt n 62 then (if Nat.blt n 61 then 0xeb else 0x27) else (if Nat.blt n 63 then 0xb2 else 0x75))
    else
      if Nat.blt n 96 then
        if Nat.blt n 80 then
          if Nat.blt n 72 then
            if Nat.blt n 68 then
              (if Nat.blt n 66 then (if Nat.blt n 65 then 0x09 else 0x83) else (if Nat.blt n 67 then 0x2c else 0x1a))
            else
              (if Nat.blt n 70 then (if Nat.blt n 69 then 0x1b else 0x6e) else (if Nat.blt n 71 then 0x5a else 0xa0))
          else
            if Nat.blt n 76 then
              (if Nat.blt n 74 then (if Nat.blt n 73 then 0x52 else 0x3b) else (if Nat.blt n 75 then 0xd6 else 0xb3))
            else
              (if Nat.blt n 78 then (if Nat.blt n 77 then 0x29 else 0xe3) else (if Nat.blt n 79 then 0x2f else 0x84))
        else
          if Nat.blt n 88 then
            if Nat.blt n 84 then
              (if Nat.blt n 82 then (if Nat.blt n 81 then 0x53 else 0xd1) else (if Nat.blt n 83 then 0x00 else 0xed))
            else
              (if Nat.blt n 86 then (if Nat.blt n 85 then 0x20 else 0xfc) else (if Nat.blt n 87 then 0xb1 else 0x5b))
          else
            if Nat.blt n 92 then
              (if Nat.blt n 90 then (if Nat.blt n 89 then 0x6a else 0xcb) else (if Nat.blt n 91 then 0xbe else 0x39))
            else
              (if Nat.blt n 94 then (if Nat.blt n 93 then 0x4a else 0x4c) else (if Nat.blt n 95 then 0x58 else 0xcf))
      else
        if Nat.blt n 112 then
          if Nat.blt n 104 then
            if Nat.blt n 100 then
              (if Nat.blt n 98 then (if Nat.blt n 97 then 0xd0 else 0xef) else (if Nat.blt n 99 then 0xaa else 0xfb))
            else
              (if Nat.blt n 102 then (if Nat.blt n 101 then 0x43 else 0x4d) else (if Nat.blt n 103 then 0x33 else 0x85))
          else
            if Nat.blt n 108 then
              (if Nat.blt n 106 then (if Nat.blt n 105 then 0x45 else 0xf9) else (if Nat.blt n 107 then 0x02 else 0x7f))
            else
              (if Nat.blt n 110 then (if Nat.blt n 109 then 0x50 else 0x3c) else (if Nat.blt n 111 then 0x9f else 0xa8))
        else
          if Nat.blt n 120 then
            if Nat.blt n 116 then
              (if Nat.blt n 114 then (if Nat.blt n 113 then 0x51 else 0xa3) else (if Nat.blt n 115 then 0x40 else 0x8f))
            else
              (if Nat.blt n 118 then (if Nat.blt n 117 then 0x92 else 0x9d) else (if Nat.blt n 119 then 0x38 else 0xf5))
          else
            if Nat.blt n 124 then
              (if Nat.blt n 122 then (if Nat.blt n 121 then 0xbc else 0xb6) else (if Nat.blt n 123 then 0xda else 0x21))
            else
              (if Nat.blt n 126 then (if Nat.blt n 125 then 0x10 else 0xff) else (if Nat.blt n 127 then 0xf3 else 0xd2))
  else
    if Nat.blt n 192 then
      if Nat.blt n 160 then
        if Nat.blt n 144 then
          if Nat.blt n 136 then
            if Nat.blt n 132 then
              (if Nat.blt n 130 then (if Nat.blt n 129 then 0xcd else 0x0c) else (if Nat.blt n 131 then 0x13 else 0xec))
            else
              (if Nat.blt n 134 then (if Nat.blt n 133 then 0x5f else 0x97) else (if Nat.blt n 135 then 0x44 else 0x17))
          else
            if Nat.blt n 140 then
              (if Nat.blt n 138 then (if Nat.blt n 137 then 0xc4 else 0xa7) else (if Nat.blt n 139 then 0x7e else 0x3d))
            else
              (if Nat.blt n 142 then (if Nat.blt n 141 then 0x64 else 0x5d) else (if Nat.blt n 143 then 0x19 else 0x73))
        else
          if Nat.blt n 152 then
            if Nat.blt n 148 then
              (if Nat.blt n 146 then (if Nat.blt n 145 then 0x60 else 0x81) else (if Nat.blt n 147 then 0x4f else 0xdc))
            else
              (if Nat.blt n 150 then (if Nat.blt n 149 then 0x22 else 0x2a) else (if Nat.blt n 151 then 0x90 else 0x88))
          else
            if Nat.blt n 156 then
              (if Nat.blt n 154 then (if Nat.blt n 153 then 0x46 else 0xee) else (if Nat.blt n 155 then 0xb8 else 0x14))
            else
              (if Nat.blt n 158 then (if Nat.blt n 157 then 0xde else 0x5e) else (if Nat.blt n 159 then 0x0b else 0xdb))
      else
        if Nat.blt n 176 then
          if Nat.blt n 168 then
            if Nat.blt n 164 then
              (if Nat.blt n 162 then (if Nat.blt n 161 then 0xe0 else 0x32) else (if Nat.blt n 163 then 0x3a else 0x0a))
            else
              (if Nat.blt n 166 then (if Nat.blt n 165 then 0x49 else 0x06) else (if Nat.blt n 167 then 0x24 else 0x5c))
          else
            if Nat.blt n 172 then
              (if Nat.blt n 170 then (if Nat.blt n 169 then 0xc2 else 0xd3) else (if Nat.blt n 171 then 0xac else 0x62))
            else
              (if Nat.blt n 174 then (if Nat.blt n 173 then 0x91 else 0x95) else (if Nat.blt n 175 then 0xe4 else 0x79))
        else
          if Nat.blt n 184 then
            if Nat.blt n 180 then
              (if Nat.blt n 178 then (if Nat.blt n 177 then 0xe7 else 0xc8) else (if Nat.blt n 179 then 0x37 else 0x6d))
            else
              (if Nat.blt n 182 then (if Nat.blt n 181 then 0x8d else 0xd5) else (if Nat.blt n 183 then 0x4e else 0xa9))
          else
            if Nat.blt n 188 then
              (if Nat.blt n 186 then (if Nat.blt n 185 then 0x6c else 0x56) else (if Nat.blt n 187 then 0xf4 else 0xea))
            else
              (if Nat.blt n 190 then (if Nat.blt n 189 then 0x65 else 0x7a) else (if Nat.blt n 191 then 0xae else 0x08))
    else
      if Nat.blt n 224 then
        if Nat.blt n 208 then
          if Nat.blt n 200 then
            if Nat.blt n 196 then
              (if Nat.blt n 194 then (if Nat.blt n 193 then 0xba else 0x78) else (if Nat.blt n 195 then 0x25 else 0x2e))
            else
              (if Nat.blt n 198 then (if Nat.blt n 197 then 0x1c else 0xa6) else (if Nat.blt n 199 then 0xb4 else 0xc6))
          else
            if Nat.blt n 204 then
              (if Nat.blt n 202 then (if Nat.blt n 201 then 0xe8 else 0xdd) else (if Nat.blt n 203 then 0x74 else 0x1f))
            else
              (if Nat.blt n 206 then (if Nat.blt n 205 then 0x4b else 0xbd) else (if Nat.blt n 207 then 0x8b else 0x8a))
        else
          if Nat.blt n 216 then
            if Nat.blt n 212 then
              (if Nat.blt n 210 then (if Nat.blt n 209 then 0x70 else 0x3e) else (if Nat.blt n 211 then 0xb5 else 0x66))
            else
              (if Nat.blt n 214 then (if Nat.blt n 213 then 0x48 else 0x03) else (if Nat.blt n 215 then 0xf6 else 0x0e))
          else
            if Nat.blt n 220 then
              (if Nat.blt n 218 then (if Nat.blt n 217 then 0x61 else 0x35) else (if Nat.blt n 219 then 0x57 else 0xb9))
            else
              (if Nat.blt n 222 then (if Nat.blt n 221 then 0x86 else 0xc1) else (if Nat.blt n 223 then 0x1d else 0x9e))
      else
        if Nat.blt n 240 then
          if Nat.blt n 232 then
            if Nat.blt n 228 then
              (if Nat.blt n 226 then (if Nat.blt n 225 then 0xe1 else 0xf8) else (if Nat.blt n 227 then 0x98 else 0x11))
            else
              (if Nat.blt n 230 then (if Nat.blt n 229 then 0x69 else 0xd9) else (if Nat.blt n 231 then 0x8e else 0x94))
          else
            if Nat.blt n 236 then
              (if Nat.blt n 234 then (if Nat.blt n 233 then 0x9b else 0x1e) else (if Nat.blt n 235 then 0x87 else 0xe9))
            else
              (if Nat.blt n 238 then (if Nat.blt n 237 then 0xce else 0x55) else (if Nat.blt n 239 then 0x28 else 0xdf))
        else
          if Nat.blt n 248 then
            if Nat.blt n 244 then
              (if Nat.blt n 242 then (if Nat.blt n 241 then 0x8c else 0xa1) else (if Nat.blt n 243 then 0x89 else 0x0d))
            else
              (if Nat.blt n 246 then (if Nat.blt n 245 then 0xbf else 0xe6) else (if Nat.blt n 247 then 0x42 else 0x68))
          else
            if Nat.blt n 252 then
              (if Nat.blt n 250 then (if Nat.blt n 249 then 0x41 else 0x99) else (if Nat.blt n 251 then 0x2d else 0x0f))
            else
              (if Nat.blt n 254 then (if Nat.blt n 253 then 0xb0 else 0x54) else (if Nat.blt n 255 then 0xbb else 0x16))

set_option maxRecDepth 4096 in
theorem sbox_size : aesSBoxTable.size = 256 := by decide

set_option maxRecDepth 4096 in
theorem aes_sbox : ∀ (x : BitVec 8),
    (aesSBoxTable[x.toNat]'(by rw [sbox_size]; exact x.isLt)).toNat = fastAesSBoxByte x.toNat := by
  decide
