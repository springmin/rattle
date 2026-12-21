-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.State

namespace Arm64

/-- SVE AES S-box and inverse S-box tables. -/
def sveAesSbox : Nat → UInt64
  | 0 => 0x63
  | 1 => 0x7C
  | 2 => 0x77
  | 3 => 0x7B
  | 4 => 0xF2
  | 5 => 0x6B
  | 6 => 0x6F
  | 7 => 0xC5
  | 8 => 0x30
  | 9 => 0x01
  | 10 => 0x67
  | 11 => 0x2B
  | 12 => 0xFE
  | 13 => 0xD7
  | 14 => 0xAB
  | 15 => 0x76
  | 16 => 0xCA
  | 17 => 0x82
  | 18 => 0xC9
  | 19 => 0x7D
  | 20 => 0xFA
  | 21 => 0x59
  | 22 => 0x47
  | 23 => 0xF0
  | 24 => 0xAD
  | 25 => 0xD4
  | 26 => 0xA2
  | 27 => 0xAF
  | 28 => 0x9C
  | 29 => 0xA4
  | 30 => 0x72
  | 31 => 0xC0
  | 32 => 0xB7
  | 33 => 0xFD
  | 34 => 0x93
  | 35 => 0x26
  | 36 => 0x36
  | 37 => 0x3F
  | 38 => 0xF7
  | 39 => 0xCC
  | 40 => 0x34
  | 41 => 0xA5
  | 42 => 0xE5
  | 43 => 0xF1
  | 44 => 0x71
  | 45 => 0xD8
  | 46 => 0x31
  | 47 => 0x15
  | 48 => 0x04
  | 49 => 0xC7
  | 50 => 0x23
  | 51 => 0xC3
  | 52 => 0x18
  | 53 => 0x96
  | 54 => 0x05
  | 55 => 0x9A
  | 56 => 0x07
  | 57 => 0x12
  | 58 => 0x80
  | 59 => 0xE2
  | 60 => 0xEB
  | 61 => 0x27
  | 62 => 0xB2
  | 63 => 0x75
  | 64 => 0x09
  | 65 => 0x83
  | 66 => 0x2C
  | 67 => 0x1A
  | 68 => 0x1B
  | 69 => 0x6E
  | 70 => 0x5A
  | 71 => 0xA0
  | 72 => 0x52
  | 73 => 0x3B
  | 74 => 0xD6
  | 75 => 0xB3
  | 76 => 0x29
  | 77 => 0xE3
  | 78 => 0x2F
  | 79 => 0x84
  | 80 => 0x53
  | 81 => 0xD1
  | 82 => 0x00
  | 83 => 0xED
  | 84 => 0x20
  | 85 => 0xFC
  | 86 => 0xB1
  | 87 => 0x5B
  | 88 => 0x6A
  | 89 => 0xCB
  | 90 => 0xBE
  | 91 => 0x39
  | 92 => 0x4A
  | 93 => 0x4C
  | 94 => 0x58
  | 95 => 0xCF
  | 96 => 0xD0
  | 97 => 0xEF
  | 98 => 0xAA
  | 99 => 0xFB
  | 100 => 0x43
  | 101 => 0x4D
  | 102 => 0x33
  | 103 => 0x85
  | 104 => 0x45
  | 105 => 0xF9
  | 106 => 0x02
  | 107 => 0x7F
  | 108 => 0x50
  | 109 => 0x3C
  | 110 => 0x9F
  | 111 => 0xA8
  | 112 => 0x51
  | 113 => 0xA3
  | 114 => 0x40
  | 115 => 0x8F
  | 116 => 0x92
  | 117 => 0x9D
  | 118 => 0x38
  | 119 => 0xF5
  | 120 => 0xBC
  | 121 => 0xB6
  | 122 => 0xDA
  | 123 => 0x21
  | 124 => 0x10
  | 125 => 0xFF
  | 126 => 0xF3
  | 127 => 0xD2
  | 128 => 0xCD
  | 129 => 0x0C
  | 130 => 0x13
  | 131 => 0xEC
  | 132 => 0x5F
  | 133 => 0x97
  | 134 => 0x44
  | 135 => 0x17
  | 136 => 0xC4
  | 137 => 0xA7
  | 138 => 0x7E
  | 139 => 0x3D
  | 140 => 0x64
  | 141 => 0x5D
  | 142 => 0x19
  | 143 => 0x73
  | 144 => 0x60
  | 145 => 0x81
  | 146 => 0x4F
  | 147 => 0xDC
  | 148 => 0x22
  | 149 => 0x2A
  | 150 => 0x90
  | 151 => 0x88
  | 152 => 0x46
  | 153 => 0xEE
  | 154 => 0xB8
  | 155 => 0x14
  | 156 => 0xDE
  | 157 => 0x5E
  | 158 => 0x0B
  | 159 => 0xDB
  | 160 => 0xE0
  | 161 => 0x32
  | 162 => 0x3A
  | 163 => 0x0A
  | 164 => 0x49
  | 165 => 0x06
  | 166 => 0x24
  | 167 => 0x5C
  | 168 => 0xC2
  | 169 => 0xD3
  | 170 => 0xAC
  | 171 => 0x62
  | 172 => 0x91
  | 173 => 0x95
  | 174 => 0xE4
  | 175 => 0x79
  | 176 => 0xE7
  | 177 => 0xC8
  | 178 => 0x37
  | 179 => 0x6D
  | 180 => 0x8D
  | 181 => 0xD5
  | 182 => 0x4E
  | 183 => 0xA9
  | 184 => 0x6C
  | 185 => 0x56
  | 186 => 0xF4
  | 187 => 0xEA
  | 188 => 0x65
  | 189 => 0x7A
  | 190 => 0xAE
  | 191 => 0x08
  | 192 => 0xBA
  | 193 => 0x78
  | 194 => 0x25
  | 195 => 0x2E
  | 196 => 0x1C
  | 197 => 0xA6
  | 198 => 0xB4
  | 199 => 0xC6
  | 200 => 0xE8
  | 201 => 0xDD
  | 202 => 0x74
  | 203 => 0x1F
  | 204 => 0x4B
  | 205 => 0xBD
  | 206 => 0x8B
  | 207 => 0x8A
  | 208 => 0x70
  | 209 => 0x3E
  | 210 => 0xB5
  | 211 => 0x66
  | 212 => 0x48
  | 213 => 0x03
  | 214 => 0xF6
  | 215 => 0x0E
  | 216 => 0x61
  | 217 => 0x35
  | 218 => 0x57
  | 219 => 0xB9
  | 220 => 0x86
  | 221 => 0xC1
  | 222 => 0x1D
  | 223 => 0x9E
  | 224 => 0xE1
  | 225 => 0xF8
  | 226 => 0x98
  | 227 => 0x11
  | 228 => 0x69
  | 229 => 0xD9
  | 230 => 0x8E
  | 231 => 0x94
  | 232 => 0x9B
  | 233 => 0x1E
  | 234 => 0x87
  | 235 => 0xE9
  | 236 => 0xCE
  | 237 => 0x55
  | 238 => 0x28
  | 239 => 0xDF
  | 240 => 0x8C
  | 241 => 0xA1
  | 242 => 0x89
  | 243 => 0x0D
  | 244 => 0xBF
  | 245 => 0xE6
  | 246 => 0x42
  | 247 => 0x68
  | 248 => 0x41
  | 249 => 0x99
  | 250 => 0x2D
  | 251 => 0x0F
  | 252 => 0xB0
  | 253 => 0x54
  | 254 => 0xBB
  | 255 => 0x16
  | _ => 0

def sveAesInvSbox : Nat → UInt64
  | 0 => 0x52
  | 1 => 0x09
  | 2 => 0x6A
  | 3 => 0xD5
  | 4 => 0x30
  | 5 => 0x36
  | 6 => 0xA5
  | 7 => 0x38
  | 8 => 0xBF
  | 9 => 0x40
  | 10 => 0xA3
  | 11 => 0x9E
  | 12 => 0x81
  | 13 => 0xF3
  | 14 => 0xD7
  | 15 => 0xFB
  | 16 => 0x7C
  | 17 => 0xE3
  | 18 => 0x39
  | 19 => 0x82
  | 20 => 0x9B
  | 21 => 0x2F
  | 22 => 0xFF
  | 23 => 0x87
  | 24 => 0x34
  | 25 => 0x8E
  | 26 => 0x43
  | 27 => 0x44
  | 28 => 0xC4
  | 29 => 0xDE
  | 30 => 0xE9
  | 31 => 0xCB
  | 32 => 0x54
  | 33 => 0x7B
  | 34 => 0x94
  | 35 => 0x32
  | 36 => 0xA6
  | 37 => 0xC2
  | 38 => 0x23
  | 39 => 0x3D
  | 40 => 0xEE
  | 41 => 0x4C
  | 42 => 0x95
  | 43 => 0x0B
  | 44 => 0x42
  | 45 => 0xFA
  | 46 => 0xC3
  | 47 => 0x4E
  | 48 => 0x08
  | 49 => 0x2E
  | 50 => 0xA1
  | 51 => 0x66
  | 52 => 0x28
  | 53 => 0xD9
  | 54 => 0x24
  | 55 => 0xB2
  | 56 => 0x76
  | 57 => 0x5B
  | 58 => 0xA2
  | 59 => 0x49
  | 60 => 0x6D
  | 61 => 0x8B
  | 62 => 0xD1
  | 63 => 0x25
  | 64 => 0x72
  | 65 => 0xF8
  | 66 => 0xF6
  | 67 => 0x64
  | 68 => 0x86
  | 69 => 0x68
  | 70 => 0x98
  | 71 => 0x16
  | 72 => 0xD4
  | 73 => 0xA4
  | 74 => 0x5C
  | 75 => 0xCC
  | 76 => 0x5D
  | 77 => 0x65
  | 78 => 0xB6
  | 79 => 0x92
  | 80 => 0x6C
  | 81 => 0x70
  | 82 => 0x48
  | 83 => 0x50
  | 84 => 0xFD
  | 85 => 0xED
  | 86 => 0xB9
  | 87 => 0xDA
  | 88 => 0x5E
  | 89 => 0x15
  | 90 => 0x46
  | 91 => 0x57
  | 92 => 0xA7
  | 93 => 0x8D
  | 94 => 0x9D
  | 95 => 0x84
  | 96 => 0x90
  | 97 => 0xD8
  | 98 => 0xAB
  | 99 => 0x00
  | 100 => 0x8C
  | 101 => 0xBC
  | 102 => 0xD3
  | 103 => 0x0A
  | 104 => 0xF7
  | 105 => 0xE4
  | 106 => 0x58
  | 107 => 0x05
  | 108 => 0xB8
  | 109 => 0xB3
  | 110 => 0x45
  | 111 => 0x06
  | 112 => 0xD0
  | 113 => 0x2C
  | 114 => 0x1E
  | 115 => 0x8F
  | 116 => 0xCA
  | 117 => 0x3F
  | 118 => 0x0F
  | 119 => 0x02
  | 120 => 0xC1
  | 121 => 0xAF
  | 122 => 0xBD
  | 123 => 0x03
  | 124 => 0x01
  | 125 => 0x13
  | 126 => 0x8A
  | 127 => 0x6B
  | 128 => 0x3A
  | 129 => 0x91
  | 130 => 0x11
  | 131 => 0x41
  | 132 => 0x4F
  | 133 => 0x67
  | 134 => 0xDC
  | 135 => 0xEA
  | 136 => 0x97
  | 137 => 0xF2
  | 138 => 0xCF
  | 139 => 0xCE
  | 140 => 0xF0
  | 141 => 0xB4
  | 142 => 0xE6
  | 143 => 0x73
  | 144 => 0x96
  | 145 => 0xAC
  | 146 => 0x74
  | 147 => 0x22
  | 148 => 0xE7
  | 149 => 0xAD
  | 150 => 0x35
  | 151 => 0x85
  | 152 => 0xE2
  | 153 => 0xF9
  | 154 => 0x37
  | 155 => 0xE8
  | 156 => 0x1C
  | 157 => 0x75
  | 158 => 0xDF
  | 159 => 0x6E
  | 160 => 0x47
  | 161 => 0xF1
  | 162 => 0x1A
  | 163 => 0x71
  | 164 => 0x1D
  | 165 => 0x29
  | 166 => 0xC5
  | 167 => 0x89
  | 168 => 0x6F
  | 169 => 0xB7
  | 170 => 0x62
  | 171 => 0x0E
  | 172 => 0xAA
  | 173 => 0x18
  | 174 => 0xBE
  | 175 => 0x1B
  | 176 => 0xFC
  | 177 => 0x56
  | 178 => 0x3E
  | 179 => 0x4B
  | 180 => 0xC6
  | 181 => 0xD2
  | 182 => 0x79
  | 183 => 0x20
  | 184 => 0x9A
  | 185 => 0xDB
  | 186 => 0xC0
  | 187 => 0xFE
  | 188 => 0x78
  | 189 => 0xCD
  | 190 => 0x5A
  | 191 => 0xF4
  | 192 => 0x1F
  | 193 => 0xDD
  | 194 => 0xA8
  | 195 => 0x33
  | 196 => 0x88
  | 197 => 0x07
  | 198 => 0xC7
  | 199 => 0x31
  | 200 => 0xB1
  | 201 => 0x12
  | 202 => 0x10
  | 203 => 0x59
  | 204 => 0x27
  | 205 => 0x80
  | 206 => 0xEC
  | 207 => 0x5F
  | 208 => 0x60
  | 209 => 0x51
  | 210 => 0x7F
  | 211 => 0xA9
  | 212 => 0x19
  | 213 => 0xB5
  | 214 => 0x4A
  | 215 => 0x0D
  | 216 => 0x2D
  | 217 => 0xE5
  | 218 => 0x7A
  | 219 => 0x9F
  | 220 => 0x93
  | 221 => 0xC9
  | 222 => 0x9C
  | 223 => 0xEF
  | 224 => 0xA0
  | 225 => 0xE0
  | 226 => 0x3B
  | 227 => 0x4D
  | 228 => 0xAE
  | 229 => 0x2A
  | 230 => 0xF5
  | 231 => 0xB0
  | 232 => 0xC8
  | 233 => 0xEB
  | 234 => 0xBB
  | 235 => 0x3C
  | 236 => 0x83
  | 237 => 0x53
  | 238 => 0x99
  | 239 => 0x61
  | 240 => 0x17
  | 241 => 0x2B
  | 242 => 0x04
  | 243 => 0x7E
  | 244 => 0xBA
  | 245 => 0x77
  | 246 => 0xD6
  | 247 => 0x26
  | 248 => 0xE1
  | 249 => 0x69
  | 250 => 0x14
  | 251 => 0x63
  | 252 => 0x55
  | 253 => 0x21
  | 254 => 0x0C
  | 255 => 0x7D
  | _ => 0

def sveAesXtime (x : UInt64) : UInt64 :=
  let xb := x &&& (0xFF : UInt64)
  let s := (xb <<< UInt64.ofNat 1) &&& (0xFF : UInt64)
  if (xb &&& (0x80 : UInt64)) != 0 then (s ^^^ (0x1B : UInt64)) &&& (0xFF : UInt64)
  else s

def sveAesGmul (a b : UInt64) : UInt64 :=
  let rec go : Nat → UInt64 → UInt64 → UInt64 → UInt64
    | 0, _, _, acc => acc
    | fuel + 1, aa, bb, acc =>
        let acc' := if (bb &&& (1 : UInt64)) != 0 then acc ^^^ aa else acc
        go fuel (sveAesXtime aa) (bb >>> UInt64.ofNat 1) acc'
  go 8 (a &&& (0xFF : UInt64)) (b &&& (0xFF : UInt64)) 0

def sveAesRoundZ (decrypt : Bool) (vl : Nat) (zn zm : ZReg) : ZReg :=
  let blocks := vl / 128
  let rec goBlock : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, b, acc =>
        let base := b * 16
        let rec goByte : Nat → Nat → ZReg → ZReg
          | 0, _, a => a
          | f + 1, i, a =>
              let row := i % 4
              let col := i / 4
              let srcCol := if decrypt then (col + 4 - row) % 4 else (col + row) % 4
              let srcIdx := row + 4 * srcCol
              let x := (zn.getLane 8 (base + srcIdx) ^^^
                zm.getLane 8 (base + srcIdx)) &&& (0xFF : UInt64)
              let v := if decrypt then sveAesInvSbox x.toNat else sveAesSbox x.toNat
              goByte f (i + 1) (a.setLane 8 (base + i) v)
        goBlock fuel (b + 1) (goByte 16 0 acc)
  goBlock blocks 0 ZReg.zero

def sveAesMixZ (inverse : Bool) (vl : Nat) (zn : ZReg) : ZReg :=
  let blocks := vl / 128
  let rec goBlock : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, b, acc =>
        let base := b * 16
        let rec goCol : Nat → Nat → ZReg → ZReg
          | 0, _, a => a
          | f + 1, c, a =>
              let i := base + 4 * c
              let a0 := zn.getLane 8 i &&& (0xFF : UInt64)
              let a1 := zn.getLane 8 (i + 1) &&& (0xFF : UInt64)
              let a2 := zn.getLane 8 (i + 2) &&& (0xFF : UInt64)
              let a3 := zn.getLane 8 (i + 3) &&& (0xFF : UInt64)
              let o0 : UInt64 :=
                if inverse then
                  sveAesGmul a0 14 ^^^ sveAesGmul a1 11 ^^^
                    sveAesGmul a2 13 ^^^ sveAesGmul a3 9
                else
                  sveAesGmul a0 2 ^^^ sveAesGmul a1 3 ^^^ a2 ^^^ a3
              let o1 : UInt64 :=
                if inverse then
                  sveAesGmul a0 9 ^^^ sveAesGmul a1 14 ^^^
                    sveAesGmul a2 11 ^^^ sveAesGmul a3 13
                else
                  a0 ^^^ sveAesGmul a1 2 ^^^ sveAesGmul a2 3 ^^^ a3
              let o2 : UInt64 :=
                if inverse then
                  sveAesGmul a0 13 ^^^ sveAesGmul a1 9 ^^^
                    sveAesGmul a2 14 ^^^ sveAesGmul a3 11
                else
                  a0 ^^^ a1 ^^^ sveAesGmul a2 2 ^^^ sveAesGmul a3 3
              let o3 : UInt64 :=
                if inverse then
                  sveAesGmul a0 11 ^^^ sveAesGmul a1 13 ^^^
                    sveAesGmul a2 9 ^^^ sveAesGmul a3 14
                else
                  sveAesGmul a0 3 ^^^ a1 ^^^ a2 ^^^ sveAesGmul a3 2
              let a' := (((a.setLane 8 i o0).setLane 8 (i + 1) o1).setLane 8 (i + 2) o2).setLane 8 (i + 3) o3
              goCol f (c + 1) a'
        goBlock fuel (b + 1) (goCol 4 0 acc)
  goBlock blocks 0 ZReg.zero


/-- Build the per-128-bit-segment key vector for AESEMC/AESDIMC: each
    512-bit group selects one 128-bit key segment indexed by `index`. -/
def sveAes2KeyZ (vl index : Nat) (zm : ZReg) : ZReg :=
  let segments := vl / 128
  let effIndex :=
    if vl == 128 then 0
    else if vl == 256 then index % 2
    else index % 4
  let rec copySeg (s keySeg b fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let v := zm.getLane 8 (keySeg * 16 + b) &&& (0xFF : UInt64)
        copySeg s keySeg (b + 1) f (acc.setLane 8 (s * 16 + b) v)
  let rec go (s fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let keyIdx := (s - s % 4) + effIndex
        go (s + 1) f (copySeg s keyIdx 0 16 acc)
  go 0 segments ZReg.zero

/-- AESEMC/AESDIMC multi-vector round: AddRoundKey using the indexed key
    segment, then ShiftRows/SubBytes and MixColumns (or inverse operations
    when `decrypt` is true). -/
def sveAes2Z (decrypt : Bool) (vl index : Nat) (zn zm : ZReg) : ZReg :=
  let key := sveAes2KeyZ vl index zm
  sveAesMixZ decrypt vl (sveAesRoundZ decrypt vl zn key)

end Arm64
