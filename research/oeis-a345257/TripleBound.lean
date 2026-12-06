import HatCert0
import HatCert1
import HatCert2
import HatCert3
import HatCert4
import HatCert5
import HatCert6
import HatCert7
import HatCert8
import HatCert9
import HatCert10
import HatCert11
import HatCert12
import HatCert13
import HatCert14
import HatCert15
namespace HatBlocks
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem chunk (i : Nat) (hi : i < 256) :
    (List.range 256).all (fun k => decide (best (256*i+k) ≤ 448)) = true := by
  match i with
  | 0 => exact chunk0
  | 1 => exact chunk1
  | 2 => exact chunk2
  | 3 => exact chunk3
  | 4 => exact chunk4
  | 5 => exact chunk5
  | 6 => exact chunk6
  | 7 => exact chunk7
  | 8 => exact chunk8
  | 9 => exact chunk9
  | 10 => exact chunk10
  | 11 => exact chunk11
  | 12 => exact chunk12
  | 13 => exact chunk13
  | 14 => exact chunk14
  | 15 => exact chunk15
  | 16 => exact chunk16
  | 17 => exact chunk17
  | 18 => exact chunk18
  | 19 => exact chunk19
  | 20 => exact chunk20
  | 21 => exact chunk21
  | 22 => exact chunk22
  | 23 => exact chunk23
  | 24 => exact chunk24
  | 25 => exact chunk25
  | 26 => exact chunk26
  | 27 => exact chunk27
  | 28 => exact chunk28
  | 29 => exact chunk29
  | 30 => exact chunk30
  | 31 => exact chunk31
  | 32 => exact chunk32
  | 33 => exact chunk33
  | 34 => exact chunk34
  | 35 => exact chunk35
  | 36 => exact chunk36
  | 37 => exact chunk37
  | 38 => exact chunk38
  | 39 => exact chunk39
  | 40 => exact chunk40
  | 41 => exact chunk41
  | 42 => exact chunk42
  | 43 => exact chunk43
  | 44 => exact chunk44
  | 45 => exact chunk45
  | 46 => exact chunk46
  | 47 => exact chunk47
  | 48 => exact chunk48
  | 49 => exact chunk49
  | 50 => exact chunk50
  | 51 => exact chunk51
  | 52 => exact chunk52
  | 53 => exact chunk53
  | 54 => exact chunk54
  | 55 => exact chunk55
  | 56 => exact chunk56
  | 57 => exact chunk57
  | 58 => exact chunk58
  | 59 => exact chunk59
  | 60 => exact chunk60
  | 61 => exact chunk61
  | 62 => exact chunk62
  | 63 => exact chunk63
  | 64 => exact chunk64
  | 65 => exact chunk65
  | 66 => exact chunk66
  | 67 => exact chunk67
  | 68 => exact chunk68
  | 69 => exact chunk69
  | 70 => exact chunk70
  | 71 => exact chunk71
  | 72 => exact chunk72
  | 73 => exact chunk73
  | 74 => exact chunk74
  | 75 => exact chunk75
  | 76 => exact chunk76
  | 77 => exact chunk77
  | 78 => exact chunk78
  | 79 => exact chunk79
  | 80 => exact chunk80
  | 81 => exact chunk81
  | 82 => exact chunk82
  | 83 => exact chunk83
  | 84 => exact chunk84
  | 85 => exact chunk85
  | 86 => exact chunk86
  | 87 => exact chunk87
  | 88 => exact chunk88
  | 89 => exact chunk89
  | 90 => exact chunk90
  | 91 => exact chunk91
  | 92 => exact chunk92
  | 93 => exact chunk93
  | 94 => exact chunk94
  | 95 => exact chunk95
  | 96 => exact chunk96
  | 97 => exact chunk97
  | 98 => exact chunk98
  | 99 => exact chunk99
  | 100 => exact chunk100
  | 101 => exact chunk101
  | 102 => exact chunk102
  | 103 => exact chunk103
  | 104 => exact chunk104
  | 105 => exact chunk105
  | 106 => exact chunk106
  | 107 => exact chunk107
  | 108 => exact chunk108
  | 109 => exact chunk109
  | 110 => exact chunk110
  | 111 => exact chunk111
  | 112 => exact chunk112
  | 113 => exact chunk113
  | 114 => exact chunk114
  | 115 => exact chunk115
  | 116 => exact chunk116
  | 117 => exact chunk117
  | 118 => exact chunk118
  | 119 => exact chunk119
  | 120 => exact chunk120
  | 121 => exact chunk121
  | 122 => exact chunk122
  | 123 => exact chunk123
  | 124 => exact chunk124
  | 125 => exact chunk125
  | 126 => exact chunk126
  | 127 => exact chunk127
  | 128 => exact chunk128
  | 129 => exact chunk129
  | 130 => exact chunk130
  | 131 => exact chunk131
  | 132 => exact chunk132
  | 133 => exact chunk133
  | 134 => exact chunk134
  | 135 => exact chunk135
  | 136 => exact chunk136
  | 137 => exact chunk137
  | 138 => exact chunk138
  | 139 => exact chunk139
  | 140 => exact chunk140
  | 141 => exact chunk141
  | 142 => exact chunk142
  | 143 => exact chunk143
  | 144 => exact chunk144
  | 145 => exact chunk145
  | 146 => exact chunk146
  | 147 => exact chunk147
  | 148 => exact chunk148
  | 149 => exact chunk149
  | 150 => exact chunk150
  | 151 => exact chunk151
  | 152 => exact chunk152
  | 153 => exact chunk153
  | 154 => exact chunk154
  | 155 => exact chunk155
  | 156 => exact chunk156
  | 157 => exact chunk157
  | 158 => exact chunk158
  | 159 => exact chunk159
  | 160 => exact chunk160
  | 161 => exact chunk161
  | 162 => exact chunk162
  | 163 => exact chunk163
  | 164 => exact chunk164
  | 165 => exact chunk165
  | 166 => exact chunk166
  | 167 => exact chunk167
  | 168 => exact chunk168
  | 169 => exact chunk169
  | 170 => exact chunk170
  | 171 => exact chunk171
  | 172 => exact chunk172
  | 173 => exact chunk173
  | 174 => exact chunk174
  | 175 => exact chunk175
  | 176 => exact chunk176
  | 177 => exact chunk177
  | 178 => exact chunk178
  | 179 => exact chunk179
  | 180 => exact chunk180
  | 181 => exact chunk181
  | 182 => exact chunk182
  | 183 => exact chunk183
  | 184 => exact chunk184
  | 185 => exact chunk185
  | 186 => exact chunk186
  | 187 => exact chunk187
  | 188 => exact chunk188
  | 189 => exact chunk189
  | 190 => exact chunk190
  | 191 => exact chunk191
  | 192 => exact chunk192
  | 193 => exact chunk193
  | 194 => exact chunk194
  | 195 => exact chunk195
  | 196 => exact chunk196
  | 197 => exact chunk197
  | 198 => exact chunk198
  | 199 => exact chunk199
  | 200 => exact chunk200
  | 201 => exact chunk201
  | 202 => exact chunk202
  | 203 => exact chunk203
  | 204 => exact chunk204
  | 205 => exact chunk205
  | 206 => exact chunk206
  | 207 => exact chunk207
  | 208 => exact chunk208
  | 209 => exact chunk209
  | 210 => exact chunk210
  | 211 => exact chunk211
  | 212 => exact chunk212
  | 213 => exact chunk213
  | 214 => exact chunk214
  | 215 => exact chunk215
  | 216 => exact chunk216
  | 217 => exact chunk217
  | 218 => exact chunk218
  | 219 => exact chunk219
  | 220 => exact chunk220
  | 221 => exact chunk221
  | 222 => exact chunk222
  | 223 => exact chunk223
  | 224 => exact chunk224
  | 225 => exact chunk225
  | 226 => exact chunk226
  | 227 => exact chunk227
  | 228 => exact chunk228
  | 229 => exact chunk229
  | 230 => exact chunk230
  | 231 => exact chunk231
  | 232 => exact chunk232
  | 233 => exact chunk233
  | 234 => exact chunk234
  | 235 => exact chunk235
  | 236 => exact chunk236
  | 237 => exact chunk237
  | 238 => exact chunk238
  | 239 => exact chunk239
  | 240 => exact chunk240
  | 241 => exact chunk241
  | 242 => exact chunk242
  | 243 => exact chunk243
  | 244 => exact chunk244
  | 245 => exact chunk245
  | 246 => exact chunk246
  | 247 => exact chunk247
  | 248 => exact chunk248
  | 249 => exact chunk249
  | 250 => exact chunk250
  | 251 => exact chunk251
  | 252 => exact chunk252
  | 253 => exact chunk253
  | 254 => exact chunk254
  | 255 => exact chunk255
  | i+256 => omega

theorem triple_best (a : Nat) (ha : a < 65536) : best a ≤ 448 := by
  have h := List.all_eq_true.mp (chunk (a / 256) (by omega)) (a % 256) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h
  have hkey : 256 * (a / 256) + a % 256 = a := by omega
  rwa [hkey] at h

theorem triple_score (a b : Nat) (ha : a < 65536) : score a b ≤ 448 :=
  (score_le_best a b).trans (triple_best a ha)

end HatBlocks
#print axioms HatBlocks.triple_score
