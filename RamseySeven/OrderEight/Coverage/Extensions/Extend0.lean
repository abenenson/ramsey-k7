import RamseySeven.OrderEight.Coverage.Early

/-! # Vertex extension checks -/

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

namespace Comparison.Cover

private theorem e0 : Range 7 deck7 deck8 0 1 :=
  fromCheck [h7_0] rfl (by decide +kernel)

private theorem e1 : Range 7 deck7 deck8 1 2 :=
  fromCheck [h7_1] rfl (by decide +kernel)

private theorem e2 : Range 7 deck7 deck8 2 3 :=
  fromCheck [h7_2] rfl (by decide +kernel)

private theorem e3 : Range 7 deck7 deck8 3 4 :=
  fromCheck [h7_3] rfl (by decide +kernel)

private theorem e4 : Range 7 deck7 deck8 4 5 :=
  fromCheck [h7_4] rfl (by decide +kernel)

private theorem e5 : Range 7 deck7 deck8 5 6 :=
  fromCheck [h7_5] rfl (by decide +kernel)

private theorem e6 : Range 7 deck7 deck8 6 7 :=
  fromCheck [h7_6] rfl (by decide +kernel)

private theorem e7 : Range 7 deck7 deck8 7 8 :=
  fromCheck [h7_7] rfl (by decide +kernel)

private theorem e8 : Range 7 deck7 deck8 8 9 :=
  fromCheck [h7_8] rfl (by decide +kernel)

private theorem e9 : Range 7 deck7 deck8 9 10 :=
  fromCheck [h7_9] rfl (by decide +kernel)

private theorem e10 : Range 7 deck7 deck8 10 11 :=
  fromCheck [h7_10] rfl (by decide +kernel)

private theorem e11 : Range 7 deck7 deck8 11 12 :=
  fromCheck [h7_11] rfl (by decide +kernel)

private theorem e12 : Range 7 deck7 deck8 12 13 :=
  fromCheck [h7_12] rfl (by decide +kernel)

private theorem e13 : Range 7 deck7 deck8 13 14 :=
  fromCheck [h7_13] rfl (by decide +kernel)

private theorem e14 : Range 7 deck7 deck8 14 15 :=
  fromCheck [h7_14] rfl (by decide +kernel)

private theorem e15 : Range 7 deck7 deck8 15 16 :=
  fromCheck [h7_15] rfl (by decide +kernel)

private theorem e16 : Range 7 deck7 deck8 16 17 :=
  fromCheck [h7_16] rfl (by decide +kernel)

private theorem e17 : Range 7 deck7 deck8 17 18 :=
  fromCheck [h7_17] rfl (by decide +kernel)

private theorem e18 : Range 7 deck7 deck8 18 19 :=
  fromCheck [h7_18] rfl (by decide +kernel)

private theorem e19 : Range 7 deck7 deck8 19 20 :=
  fromCheck [h7_19] rfl (by decide +kernel)

private theorem e20 : Range 7 deck7 deck8 20 21 :=
  fromCheck [h7_20] rfl (by decide +kernel)

private theorem e21 : Range 7 deck7 deck8 21 22 :=
  fromCheck [h7_21] rfl (by decide +kernel)

private theorem e22 : Range 7 deck7 deck8 22 23 :=
  fromCheck [h7_22] rfl (by decide +kernel)

private theorem e23 : Range 7 deck7 deck8 23 24 :=
  fromCheck [h7_23] rfl (by decide +kernel)

private theorem e24 : Range 7 deck7 deck8 24 25 :=
  fromCheck [h7_24] rfl (by decide +kernel)

private theorem e25 : Range 7 deck7 deck8 25 26 :=
  fromCheck [h7_25] rfl (by decide +kernel)

private theorem e26 : Range 7 deck7 deck8 26 27 :=
  fromCheck [h7_26] rfl (by decide +kernel)

private theorem e27 : Range 7 deck7 deck8 27 28 :=
  fromCheck [h7_27] rfl (by decide +kernel)

private theorem e28 : Range 7 deck7 deck8 28 29 :=
  fromCheck [h7_28] rfl (by decide +kernel)

private theorem e29 : Range 7 deck7 deck8 29 30 :=
  fromCheck [h7_29] rfl (by decide +kernel)

private theorem e30 : Range 7 deck7 deck8 30 31 :=
  fromCheck [h7_30] rfl (by decide +kernel)

private theorem e31 : Range 7 deck7 deck8 31 32 :=
  fromCheck [h7_31] rfl (by decide +kernel)

private theorem e32 : Range 7 deck7 deck8 32 33 :=
  fromCheck [h7_32] rfl (by decide +kernel)

private theorem e33 : Range 7 deck7 deck8 33 34 :=
  fromCheck [h7_33] rfl (by decide +kernel)

private theorem e34 : Range 7 deck7 deck8 34 35 :=
  fromCheck [h7_34] rfl (by decide +kernel)

private theorem e35 : Range 7 deck7 deck8 35 36 :=
  fromCheck [h7_35] rfl (by decide +kernel)

private theorem e36 : Range 7 deck7 deck8 36 37 :=
  fromCheck [h7_36] rfl (by decide +kernel)

private theorem e37 : Range 7 deck7 deck8 37 38 :=
  fromCheck [h7_37] rfl (by decide +kernel)

private theorem e38 : Range 7 deck7 deck8 38 39 :=
  fromCheck [h7_38] rfl (by decide +kernel)

private theorem e39 : Range 7 deck7 deck8 39 40 :=
  fromCheck [h7_39] rfl (by decide +kernel)

private theorem e40 : Range 7 deck7 deck8 40 41 :=
  fromCheck [h7_40] rfl (by decide +kernel)

private theorem e41 : Range 7 deck7 deck8 41 42 :=
  fromCheck [h7_41] rfl (by decide +kernel)

private theorem e42 : Range 7 deck7 deck8 42 43 :=
  fromCheck [h7_42] rfl (by decide +kernel)

private theorem e43 : Range 7 deck7 deck8 43 44 :=
  fromCheck [h7_43] rfl (by decide +kernel)

private theorem e44 : Range 7 deck7 deck8 44 45 :=
  fromCheck [h7_44] rfl (by decide +kernel)

private theorem e45 : Range 7 deck7 deck8 45 46 :=
  fromCheck [h7_45] rfl (by decide +kernel)

private theorem e46 : Range 7 deck7 deck8 46 47 :=
  fromCheck [h7_46] rfl (by decide +kernel)

private theorem e47 : Range 7 deck7 deck8 47 48 :=
  fromCheck [h7_47] rfl (by decide +kernel)

private theorem e48 : Range 7 deck7 deck8 48 49 :=
  fromCheck [h7_48] rfl (by decide +kernel)

private theorem e49 : Range 7 deck7 deck8 49 50 :=
  fromCheck [h7_49] rfl (by decide +kernel)

private theorem e50 : Range 7 deck7 deck8 50 51 :=
  fromCheck [h7_50] rfl (by decide +kernel)

private theorem e51 : Range 7 deck7 deck8 51 52 :=
  fromCheck [h7_51] rfl (by decide +kernel)

private theorem e52 : Range 7 deck7 deck8 52 53 :=
  fromCheck [h7_52] rfl (by decide +kernel)

private theorem e53 : Range 7 deck7 deck8 53 54 :=
  fromCheck [h7_53] rfl (by decide +kernel)

private theorem e54 : Range 7 deck7 deck8 54 55 :=
  fromCheck [h7_54] rfl (by decide +kernel)

private theorem e55 : Range 7 deck7 deck8 55 56 :=
  fromCheck [h7_55] rfl (by decide +kernel)

private theorem e56 : Range 7 deck7 deck8 56 57 :=
  fromCheck [h7_56] rfl (by decide +kernel)

private theorem e57 : Range 7 deck7 deck8 57 58 :=
  fromCheck [h7_57] rfl (by decide +kernel)

private theorem e58 : Range 7 deck7 deck8 58 59 :=
  fromCheck [h7_58] rfl (by decide +kernel)

private theorem e59 : Range 7 deck7 deck8 59 60 :=
  fromCheck [h7_59] rfl (by decide +kernel)

private theorem e60 : Range 7 deck7 deck8 60 61 :=
  fromCheck [h7_60] rfl (by decide +kernel)

private theorem e61 : Range 7 deck7 deck8 61 62 :=
  fromCheck [h7_61] rfl (by decide +kernel)

private theorem e62 : Range 7 deck7 deck8 62 63 :=
  fromCheck [h7_62] rfl (by decide +kernel)

private theorem e63 : Range 7 deck7 deck8 63 64 :=
  fromCheck [h7_63] rfl (by decide +kernel)

private theorem e64 : Range 7 deck7 deck8 64 65 :=
  fromCheck [h7_64] rfl (by decide +kernel)

private theorem e65 : Range 7 deck7 deck8 65 66 :=
  fromCheck [h7_65] rfl (by decide +kernel)

private theorem e66 : Range 7 deck7 deck8 66 67 :=
  fromCheck [h7_66] rfl (by decide +kernel)

private theorem e67 : Range 7 deck7 deck8 67 68 :=
  fromCheck [h7_67] rfl (by decide +kernel)

private theorem e68 : Range 7 deck7 deck8 68 69 :=
  fromCheck [h7_68] rfl (by decide +kernel)

private theorem e69 : Range 7 deck7 deck8 69 70 :=
  fromCheck [h7_69] rfl (by decide +kernel)

private theorem e70 : Range 7 deck7 deck8 70 71 :=
  fromCheck [h7_70] rfl (by decide +kernel)

private theorem e71 : Range 7 deck7 deck8 71 72 :=
  fromCheck [h7_71] rfl (by decide +kernel)

private theorem e72 : Range 7 deck7 deck8 72 73 :=
  fromCheck [h7_72] rfl (by decide +kernel)

private theorem e73 : Range 7 deck7 deck8 73 74 :=
  fromCheck [h7_73] rfl (by decide +kernel)

private theorem e74 : Range 7 deck7 deck8 74 75 :=
  fromCheck [h7_74] rfl (by decide +kernel)

private theorem e75 : Range 7 deck7 deck8 75 76 :=
  fromCheck [h7_75] rfl (by decide +kernel)

private theorem e76 : Range 7 deck7 deck8 76 77 :=
  fromCheck [h7_76] rfl (by decide +kernel)

private theorem e77 : Range 7 deck7 deck8 77 78 :=
  fromCheck [h7_77] rfl (by decide +kernel)

private theorem e78 : Range 7 deck7 deck8 78 79 :=
  fromCheck [h7_78] rfl (by decide +kernel)

private theorem e79 : Range 7 deck7 deck8 79 80 :=
  fromCheck [h7_79] rfl (by decide +kernel)

private theorem e80 : Range 7 deck7 deck8 80 81 :=
  fromCheck [h7_80] rfl (by decide +kernel)

private theorem e81 : Range 7 deck7 deck8 81 82 :=
  fromCheck [h7_81] rfl (by decide +kernel)

private theorem e82 : Range 7 deck7 deck8 82 83 :=
  fromCheck [h7_82] rfl (by decide +kernel)

private theorem e83 : Range 7 deck7 deck8 83 84 :=
  fromCheck [h7_83] rfl (by decide +kernel)

private theorem e84 : Range 7 deck7 deck8 84 85 :=
  fromCheck [h7_84] rfl (by decide +kernel)

private theorem e85 : Range 7 deck7 deck8 85 86 :=
  fromCheck [h7_85] rfl (by decide +kernel)

private theorem e86 : Range 7 deck7 deck8 86 87 :=
  fromCheck [h7_86] rfl (by decide +kernel)

private theorem e87 : Range 7 deck7 deck8 87 88 :=
  fromCheck [h7_87] rfl (by decide +kernel)

private theorem e88 : Range 7 deck7 deck8 88 89 :=
  fromCheck [h7_88] rfl (by decide +kernel)

private theorem e89 : Range 7 deck7 deck8 89 90 :=
  fromCheck [h7_89] rfl (by decide +kernel)

private theorem e90 : Range 7 deck7 deck8 90 91 :=
  fromCheck [h7_90] rfl (by decide +kernel)

private theorem e91 : Range 7 deck7 deck8 91 92 :=
  fromCheck [h7_91] rfl (by decide +kernel)

private theorem e92 : Range 7 deck7 deck8 92 93 :=
  fromCheck [h7_92] rfl (by decide +kernel)

private theorem e93 : Range 7 deck7 deck8 93 94 :=
  fromCheck [h7_93] rfl (by decide +kernel)

private theorem e94 : Range 7 deck7 deck8 94 95 :=
  fromCheck [h7_94] rfl (by decide +kernel)

private theorem e95 : Range 7 deck7 deck8 95 96 :=
  fromCheck [h7_95] rfl (by decide +kernel)

private theorem e96 : Range 7 deck7 deck8 96 97 :=
  fromCheck [h7_96] rfl (by decide +kernel)

private theorem e97 : Range 7 deck7 deck8 97 98 :=
  fromCheck [h7_97] rfl (by decide +kernel)

private theorem e98 : Range 7 deck7 deck8 98 99 :=
  fromCheck [h7_98] rfl (by decide +kernel)

private theorem e99 : Range 7 deck7 deck8 99 100 :=
  fromCheck [h7_99] rfl (by decide +kernel)

private theorem e100 : Range 7 deck7 deck8 100 101 :=
  fromCheck [h7_100] rfl (by decide +kernel)

private theorem e101 : Range 7 deck7 deck8 101 102 :=
  fromCheck [h7_101] rfl (by decide +kernel)

private theorem e102 : Range 7 deck7 deck8 102 103 :=
  fromCheck [h7_102] rfl (by decide +kernel)

private theorem e103 : Range 7 deck7 deck8 103 104 :=
  fromCheck [h7_103] rfl (by decide +kernel)

private theorem e104 : Range 7 deck7 deck8 104 105 :=
  fromCheck [h7_104] rfl (by decide +kernel)

private theorem e105 : Range 7 deck7 deck8 105 106 :=
  fromCheck [h7_105] rfl (by decide +kernel)

private theorem e106 : Range 7 deck7 deck8 106 107 :=
  fromCheck [h7_106] rfl (by decide +kernel)

private theorem e107 : Range 7 deck7 deck8 107 108 :=
  fromCheck [h7_107] rfl (by decide +kernel)

private theorem e108 : Range 7 deck7 deck8 108 109 :=
  fromCheck [h7_108] rfl (by decide +kernel)

private theorem e109 : Range 7 deck7 deck8 109 110 :=
  fromCheck [h7_109] rfl (by decide +kernel)

private theorem e110 : Range 7 deck7 deck8 110 111 :=
  fromCheck [h7_110] rfl (by decide +kernel)

private theorem e111 : Range 7 deck7 deck8 111 112 :=
  fromCheck [h7_111] rfl (by decide +kernel)

private theorem e112 : Range 7 deck7 deck8 112 113 :=
  fromCheck [h7_112] rfl (by decide +kernel)

private theorem e113 : Range 7 deck7 deck8 113 114 :=
  fromCheck [h7_113] rfl (by decide +kernel)

private theorem e114 : Range 7 deck7 deck8 114 115 :=
  fromCheck [h7_114] rfl (by decide +kernel)

private theorem e115 : Range 7 deck7 deck8 115 116 :=
  fromCheck [h7_115] rfl (by decide +kernel)

private theorem e116 : Range 7 deck7 deck8 116 117 :=
  fromCheck [h7_116] rfl (by decide +kernel)

private theorem e117 : Range 7 deck7 deck8 117 118 :=
  fromCheck [h7_117] rfl (by decide +kernel)

private theorem e118 : Range 7 deck7 deck8 118 119 :=
  fromCheck [h7_118] rfl (by decide +kernel)

private theorem e119 : Range 7 deck7 deck8 119 120 :=
  fromCheck [h7_119] rfl (by decide +kernel)

private theorem e120 : Range 7 deck7 deck8 120 121 :=
  fromCheck [h7_120] rfl (by decide +kernel)

private theorem e121 : Range 7 deck7 deck8 121 122 :=
  fromCheck [h7_121] rfl (by decide +kernel)

private theorem e122 : Range 7 deck7 deck8 122 123 :=
  fromCheck [h7_122] rfl (by decide +kernel)

private theorem e123 : Range 7 deck7 deck8 123 124 :=
  fromCheck [h7_123] rfl (by decide +kernel)

private theorem e124 : Range 7 deck7 deck8 124 125 :=
  fromCheck [h7_124] rfl (by decide +kernel)

private theorem e125 : Range 7 deck7 deck8 125 126 :=
  fromCheck [h7_125] rfl (by decide +kernel)

private theorem e126 : Range 7 deck7 deck8 126 127 :=
  fromCheck [h7_126] rfl (by decide +kernel)

private theorem e127 : Range 7 deck7 deck8 127 128 :=
  fromCheck [h7_127] rfl (by decide +kernel)

private theorem e128 : Range 7 deck7 deck8 128 129 :=
  fromCheck [h7_128] rfl (by decide +kernel)

private theorem e129 : Range 7 deck7 deck8 129 130 :=
  fromCheck [h7_129] rfl (by decide +kernel)

private theorem e130 : Range 7 deck7 deck8 130 131 :=
  fromCheck [h7_130] rfl (by decide +kernel)

private theorem e131 : Range 7 deck7 deck8 131 132 :=
  fromCheck [h7_131] rfl (by decide +kernel)

private theorem e132 : Range 7 deck7 deck8 132 133 :=
  fromCheck [h7_132] rfl (by decide +kernel)

private theorem e133 : Range 7 deck7 deck8 133 134 :=
  fromCheck [h7_133] rfl (by decide +kernel)

private theorem e134 : Range 7 deck7 deck8 134 135 :=
  fromCheck [h7_134] rfl (by decide +kernel)

private theorem e135 : Range 7 deck7 deck8 135 136 :=
  fromCheck [h7_135] rfl (by decide +kernel)

private theorem e136 : Range 7 deck7 deck8 136 137 :=
  fromCheck [h7_136] rfl (by decide +kernel)

private theorem e137 : Range 7 deck7 deck8 137 138 :=
  fromCheck [h7_137] rfl (by decide +kernel)

private theorem e138 : Range 7 deck7 deck8 138 139 :=
  fromCheck [h7_138] rfl (by decide +kernel)

private theorem e139 : Range 7 deck7 deck8 139 140 :=
  fromCheck [h7_139] rfl (by decide +kernel)

private theorem e140 : Range 7 deck7 deck8 140 141 :=
  fromCheck [h7_140] rfl (by decide +kernel)

private theorem e141 : Range 7 deck7 deck8 141 142 :=
  fromCheck [h7_141] rfl (by decide +kernel)

private theorem e142 : Range 7 deck7 deck8 142 143 :=
  fromCheck [h7_142] rfl (by decide +kernel)

private theorem e143 : Range 7 deck7 deck8 143 144 :=
  fromCheck [h7_143] rfl (by decide +kernel)

private theorem e144 : Range 7 deck7 deck8 144 145 :=
  fromCheck [h7_144] rfl (by decide +kernel)

private theorem e145 : Range 7 deck7 deck8 145 146 :=
  fromCheck [h7_145] rfl (by decide +kernel)

private theorem e146 : Range 7 deck7 deck8 146 147 :=
  fromCheck [h7_146] rfl (by decide +kernel)

private theorem e147 : Range 7 deck7 deck8 147 148 :=
  fromCheck [h7_147] rfl (by decide +kernel)

private theorem e148 : Range 7 deck7 deck8 148 149 :=
  fromCheck [h7_148] rfl (by decide +kernel)

private theorem e149 : Range 7 deck7 deck8 149 150 :=
  fromCheck [h7_149] rfl (by decide +kernel)

private theorem e150 : Range 7 deck7 deck8 150 151 :=
  fromCheck [h7_150] rfl (by decide +kernel)

private theorem e151 : Range 7 deck7 deck8 151 152 :=
  fromCheck [h7_151] rfl (by decide +kernel)

private theorem e152 : Range 7 deck7 deck8 152 153 :=
  fromCheck [h7_152] rfl (by decide +kernel)

private theorem e153 : Range 7 deck7 deck8 153 154 :=
  fromCheck [h7_153] rfl (by decide +kernel)

private theorem e154 : Range 7 deck7 deck8 154 155 :=
  fromCheck [h7_154] rfl (by decide +kernel)

private theorem e155 : Range 7 deck7 deck8 155 156 :=
  fromCheck [h7_155] rfl (by decide +kernel)

private theorem e156 : Range 7 deck7 deck8 156 157 :=
  fromCheck [h7_156] rfl (by decide +kernel)

private theorem e157 : Range 7 deck7 deck8 157 158 :=
  fromCheck [h7_157] rfl (by decide +kernel)

private theorem e158 : Range 7 deck7 deck8 158 159 :=
  fromCheck [h7_158] rfl (by decide +kernel)

private theorem e159 : Range 7 deck7 deck8 159 160 :=
  fromCheck [h7_159] rfl (by decide +kernel)

private theorem e160 : Range 7 deck7 deck8 160 161 :=
  fromCheck [h7_160] rfl (by decide +kernel)

private theorem e161 : Range 7 deck7 deck8 161 162 :=
  fromCheck [h7_161] rfl (by decide +kernel)

private theorem e162 : Range 7 deck7 deck8 162 163 :=
  fromCheck [h7_162] rfl (by decide +kernel)

private theorem e163 : Range 7 deck7 deck8 163 164 :=
  fromCheck [h7_163] rfl (by decide +kernel)

private theorem e164 : Range 7 deck7 deck8 164 165 :=
  fromCheck [h7_164] rfl (by decide +kernel)

private theorem e165 : Range 7 deck7 deck8 165 166 :=
  fromCheck [h7_165] rfl (by decide +kernel)

private theorem e166 : Range 7 deck7 deck8 166 167 :=
  fromCheck [h7_166] rfl (by decide +kernel)

private theorem e167 : Range 7 deck7 deck8 167 168 :=
  fromCheck [h7_167] rfl (by decide +kernel)

private theorem e168 : Range 7 deck7 deck8 168 169 :=
  fromCheck [h7_168] rfl (by decide +kernel)

private theorem e169 : Range 7 deck7 deck8 169 170 :=
  fromCheck [h7_169] rfl (by decide +kernel)

private theorem e170 : Range 7 deck7 deck8 170 171 :=
  fromCheck [h7_170] rfl (by decide +kernel)

private theorem e171 : Range 7 deck7 deck8 171 172 :=
  fromCheck [h7_171] rfl (by decide +kernel)

private theorem e172 : Range 7 deck7 deck8 172 173 :=
  fromCheck [h7_172] rfl (by decide +kernel)

private theorem e173 : Range 7 deck7 deck8 173 174 :=
  fromCheck [h7_173] rfl (by decide +kernel)

private theorem e174 : Range 7 deck7 deck8 174 175 :=
  fromCheck [h7_174] rfl (by decide +kernel)

private theorem e175 : Range 7 deck7 deck8 175 176 :=
  fromCheck [h7_175] rfl (by decide +kernel)

private theorem e176 : Range 7 deck7 deck8 176 177 :=
  fromCheck [h7_176] rfl (by decide +kernel)

private theorem e177 : Range 7 deck7 deck8 177 178 :=
  fromCheck [h7_177] rfl (by decide +kernel)

private theorem e178 : Range 7 deck7 deck8 178 179 :=
  fromCheck [h7_178] rfl (by decide +kernel)

private theorem e179 : Range 7 deck7 deck8 179 180 :=
  fromCheck [h7_179] rfl (by decide +kernel)

private theorem e180 : Range 7 deck7 deck8 180 181 :=
  fromCheck [h7_180] rfl (by decide +kernel)

private theorem e181 : Range 7 deck7 deck8 181 182 :=
  fromCheck [h7_181] rfl (by decide +kernel)

private theorem e182 : Range 7 deck7 deck8 182 183 :=
  fromCheck [h7_182] rfl (by decide +kernel)

private theorem e183 : Range 7 deck7 deck8 183 184 :=
  fromCheck [h7_183] rfl (by decide +kernel)

private theorem e184 : Range 7 deck7 deck8 184 185 :=
  fromCheck [h7_184] rfl (by decide +kernel)

private theorem e185 : Range 7 deck7 deck8 185 186 :=
  fromCheck [h7_185] rfl (by decide +kernel)

private theorem e186 : Range 7 deck7 deck8 186 187 :=
  fromCheck [h7_186] rfl (by decide +kernel)

private theorem e187 : Range 7 deck7 deck8 187 188 :=
  fromCheck [h7_187] rfl (by decide +kernel)

private theorem e188 : Range 7 deck7 deck8 188 189 :=
  fromCheck [h7_188] rfl (by decide +kernel)

private theorem e189 : Range 7 deck7 deck8 189 190 :=
  fromCheck [h7_189] rfl (by decide +kernel)

private theorem e190 : Range 7 deck7 deck8 190 191 :=
  fromCheck [h7_190] rfl (by decide +kernel)

private theorem e191 : Range 7 deck7 deck8 191 192 :=
  fromCheck [h7_191] rfl (by decide +kernel)

private theorem e192 : Range 7 deck7 deck8 192 193 :=
  fromCheck [h7_192] rfl (by decide +kernel)

private theorem e193 : Range 7 deck7 deck8 193 194 :=
  fromCheck [h7_193] rfl (by decide +kernel)

private theorem e194 : Range 7 deck7 deck8 194 195 :=
  fromCheck [h7_194] rfl (by decide +kernel)

private theorem e195 : Range 7 deck7 deck8 195 196 :=
  fromCheck [h7_195] rfl (by decide +kernel)

private theorem e196 : Range 7 deck7 deck8 196 197 :=
  fromCheck [h7_196] rfl (by decide +kernel)

private theorem e197 : Range 7 deck7 deck8 197 198 :=
  fromCheck [h7_197] rfl (by decide +kernel)

private theorem e198 : Range 7 deck7 deck8 198 199 :=
  fromCheck [h7_198] rfl (by decide +kernel)

private theorem e199 : Range 7 deck7 deck8 199 200 :=
  fromCheck [h7_199] rfl (by decide +kernel)

private theorem e200 : Range 7 deck7 deck8 200 201 :=
  fromCheck [h7_200] rfl (by decide +kernel)

private theorem e201 : Range 7 deck7 deck8 201 202 :=
  fromCheck [h7_201] rfl (by decide +kernel)

private theorem e202 : Range 7 deck7 deck8 202 203 :=
  fromCheck [h7_202] rfl (by decide +kernel)

private theorem e203 : Range 7 deck7 deck8 203 204 :=
  fromCheck [h7_203] rfl (by decide +kernel)

private theorem e204 : Range 7 deck7 deck8 204 205 :=
  fromCheck [h7_204] rfl (by decide +kernel)

private theorem e205 : Range 7 deck7 deck8 205 206 :=
  fromCheck [h7_205] rfl (by decide +kernel)

private theorem e206 : Range 7 deck7 deck8 206 207 :=
  fromCheck [h7_206] rfl (by decide +kernel)

private theorem e207 : Range 7 deck7 deck8 207 208 :=
  fromCheck [h7_207] rfl (by decide +kernel)

private theorem e208 : Range 7 deck7 deck8 208 209 :=
  fromCheck [h7_208] rfl (by decide +kernel)

private theorem e209 : Range 7 deck7 deck8 209 210 :=
  fromCheck [h7_209] rfl (by decide +kernel)

private theorem e210 : Range 7 deck7 deck8 210 211 :=
  fromCheck [h7_210] rfl (by decide +kernel)

private theorem e211 : Range 7 deck7 deck8 211 212 :=
  fromCheck [h7_211] rfl (by decide +kernel)

private theorem e212 : Range 7 deck7 deck8 212 213 :=
  fromCheck [h7_212] rfl (by decide +kernel)

private theorem e213 : Range 7 deck7 deck8 213 214 :=
  fromCheck [h7_213] rfl (by decide +kernel)

private theorem e214 : Range 7 deck7 deck8 214 215 :=
  fromCheck [h7_214] rfl (by decide +kernel)

private theorem e215 : Range 7 deck7 deck8 215 216 :=
  fromCheck [h7_215] rfl (by decide +kernel)

private theorem e216 : Range 7 deck7 deck8 216 217 :=
  fromCheck [h7_216] rfl (by decide +kernel)

private theorem e217 : Range 7 deck7 deck8 217 218 :=
  fromCheck [h7_217] rfl (by decide +kernel)

private theorem e218 : Range 7 deck7 deck8 218 219 :=
  fromCheck [h7_218] rfl (by decide +kernel)

private theorem e219 : Range 7 deck7 deck8 219 220 :=
  fromCheck [h7_219] rfl (by decide +kernel)

private theorem e220 : Range 7 deck7 deck8 220 221 :=
  fromCheck [h7_220] rfl (by decide +kernel)

private theorem e221 : Range 7 deck7 deck8 221 222 :=
  fromCheck [h7_221] rfl (by decide +kernel)

private theorem e222 : Range 7 deck7 deck8 222 223 :=
  fromCheck [h7_222] rfl (by decide +kernel)

private theorem e223 : Range 7 deck7 deck8 223 224 :=
  fromCheck [h7_223] rfl (by decide +kernel)

private theorem e224 : Range 7 deck7 deck8 224 225 :=
  fromCheck [h7_224] rfl (by decide +kernel)

private theorem e225 : Range 7 deck7 deck8 225 226 :=
  fromCheck [h7_225] rfl (by decide +kernel)

private theorem e226 : Range 7 deck7 deck8 226 227 :=
  fromCheck [h7_226] rfl (by decide +kernel)

private theorem e227 : Range 7 deck7 deck8 227 228 :=
  fromCheck [h7_227] rfl (by decide +kernel)

private theorem e228 : Range 7 deck7 deck8 228 229 :=
  fromCheck [h7_228] rfl (by decide +kernel)

private theorem e229 : Range 7 deck7 deck8 229 230 :=
  fromCheck [h7_229] rfl (by decide +kernel)

private theorem e230 : Range 7 deck7 deck8 230 231 :=
  fromCheck [h7_230] rfl (by decide +kernel)

private theorem e231 : Range 7 deck7 deck8 231 232 :=
  fromCheck [h7_231] rfl (by decide +kernel)

private theorem e232 : Range 7 deck7 deck8 232 233 :=
  fromCheck [h7_232] rfl (by decide +kernel)

private theorem e233 : Range 7 deck7 deck8 233 234 :=
  fromCheck [h7_233] rfl (by decide +kernel)

private theorem e234 : Range 7 deck7 deck8 234 235 :=
  fromCheck [h7_234] rfl (by decide +kernel)

private theorem e235 : Range 7 deck7 deck8 235 236 :=
  fromCheck [h7_235] rfl (by decide +kernel)

private theorem e236 : Range 7 deck7 deck8 236 237 :=
  fromCheck [h7_236] rfl (by decide +kernel)

private theorem e237 : Range 7 deck7 deck8 237 238 :=
  fromCheck [h7_237] rfl (by decide +kernel)

private theorem e238 : Range 7 deck7 deck8 238 239 :=
  fromCheck [h7_238] rfl (by decide +kernel)

private theorem e239 : Range 7 deck7 deck8 239 240 :=
  fromCheck [h7_239] rfl (by decide +kernel)

private theorem e240 : Range 7 deck7 deck8 240 241 :=
  fromCheck [h7_240] rfl (by decide +kernel)

private theorem e241 : Range 7 deck7 deck8 241 242 :=
  fromCheck [h7_241] rfl (by decide +kernel)

private theorem e242 : Range 7 deck7 deck8 242 243 :=
  fromCheck [h7_242] rfl (by decide +kernel)

private theorem e243 : Range 7 deck7 deck8 243 244 :=
  fromCheck [h7_243] rfl (by decide +kernel)

private theorem e244 : Range 7 deck7 deck8 244 245 :=
  fromCheck [h7_244] rfl (by decide +kernel)

private theorem e245 : Range 7 deck7 deck8 245 246 :=
  fromCheck [h7_245] rfl (by decide +kernel)

private theorem e246 : Range 7 deck7 deck8 246 247 :=
  fromCheck [h7_246] rfl (by decide +kernel)

private theorem e247 : Range 7 deck7 deck8 247 248 :=
  fromCheck [h7_247] rfl (by decide +kernel)

private theorem e248 : Range 7 deck7 deck8 248 249 :=
  fromCheck [h7_248] rfl (by decide +kernel)

private theorem e249 : Range 7 deck7 deck8 249 250 :=
  fromCheck [h7_249] rfl (by decide +kernel)

private theorem e250 : Range 7 deck7 deck8 250 251 :=
  fromCheck [h7_250] rfl (by decide +kernel)

private theorem e251 : Range 7 deck7 deck8 251 252 :=
  fromCheck [h7_251] rfl (by decide +kernel)

private theorem e252 : Range 7 deck7 deck8 252 253 :=
  fromCheck [h7_252] rfl (by decide +kernel)

private theorem e253 : Range 7 deck7 deck8 253 254 :=
  fromCheck [h7_253] rfl (by decide +kernel)

private theorem e254 : Range 7 deck7 deck8 254 255 :=
  fromCheck [h7_254] rfl (by decide +kernel)

private theorem e255 : Range 7 deck7 deck8 255 256 :=
  fromCheck [h7_255] rfl (by decide +kernel)

private theorem e256 : Range 7 deck7 deck8 256 257 :=
  fromCheck [h7_256] rfl (by decide +kernel)

private theorem e257 : Range 7 deck7 deck8 257 258 :=
  fromCheck [h7_257] rfl (by decide +kernel)

private theorem e258 : Range 7 deck7 deck8 258 259 :=
  fromCheck [h7_258] rfl (by decide +kernel)

private theorem e259 : Range 7 deck7 deck8 259 260 :=
  fromCheck [h7_259] rfl (by decide +kernel)

private theorem e260 : Range 7 deck7 deck8 260 261 :=
  fromCheck [h7_260] rfl (by decide +kernel)

private theorem e261 : Range 7 deck7 deck8 261 262 :=
  fromCheck [h7_261] rfl (by decide +kernel)

private theorem e262 : Range 7 deck7 deck8 262 263 :=
  fromCheck [h7_262] rfl (by decide +kernel)

private theorem e263 : Range 7 deck7 deck8 263 264 :=
  fromCheck [h7_263] rfl (by decide +kernel)

theorem stage0 : Range 7 deck7 deck8 0 264 :=
  (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e0
    e1)
    (Range.join
    e2
    e3))
    (Range.join
    (Range.join
    e4
    e5)
    (Range.join
    e6
    e7)))
    (Range.join
    (Range.join
    (Range.join
    e8
    e9)
    (Range.join
    e10
    e11))
    (Range.join
    (Range.join
    e12
    e13)
    (Range.join
    e14
    e15))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e16
    e17)
    (Range.join
    e18
    e19))
    (Range.join
    (Range.join
    e20
    e21)
    (Range.join
    e22
    e23)))
    (Range.join
    (Range.join
    (Range.join
    e24
    e25)
    (Range.join
    e26
    e27))
    (Range.join
    (Range.join
    e28
    e29)
    (Range.join
    e30
    (Range.join
    e31
    e32))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e33
    e34)
    (Range.join
    e35
    e36))
    (Range.join
    (Range.join
    e37
    e38)
    (Range.join
    e39
    e40)))
    (Range.join
    (Range.join
    (Range.join
    e41
    e42)
    (Range.join
    e43
    e44))
    (Range.join
    (Range.join
    e45
    e46)
    (Range.join
    e47
    e48))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e49
    e50)
    (Range.join
    e51
    e52))
    (Range.join
    (Range.join
    e53
    e54)
    (Range.join
    e55
    e56)))
    (Range.join
    (Range.join
    (Range.join
    e57
    e58)
    (Range.join
    e59
    e60))
    (Range.join
    (Range.join
    e61
    e62)
    (Range.join
    e63
    (Range.join
    e64
    e65)))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e66
    e67)
    (Range.join
    e68
    e69))
    (Range.join
    (Range.join
    e70
    e71)
    (Range.join
    e72
    e73)))
    (Range.join
    (Range.join
    (Range.join
    e74
    e75)
    (Range.join
    e76
    e77))
    (Range.join
    (Range.join
    e78
    e79)
    (Range.join
    e80
    e81))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e82
    e83)
    (Range.join
    e84
    e85))
    (Range.join
    (Range.join
    e86
    e87)
    (Range.join
    e88
    e89)))
    (Range.join
    (Range.join
    (Range.join
    e90
    e91)
    (Range.join
    e92
    e93))
    (Range.join
    (Range.join
    e94
    e95)
    (Range.join
    e96
    (Range.join
    e97
    e98))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e99
    e100)
    (Range.join
    e101
    e102))
    (Range.join
    (Range.join
    e103
    e104)
    (Range.join
    e105
    e106)))
    (Range.join
    (Range.join
    (Range.join
    e107
    e108)
    (Range.join
    e109
    e110))
    (Range.join
    (Range.join
    e111
    e112)
    (Range.join
    e113
    e114))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e115
    e116)
    (Range.join
    e117
    e118))
    (Range.join
    (Range.join
    e119
    e120)
    (Range.join
    e121
    e122)))
    (Range.join
    (Range.join
    (Range.join
    e123
    e124)
    (Range.join
    e125
    e126))
    (Range.join
    (Range.join
    e127
    e128)
    (Range.join
    e129
    (Range.join
    e130
    e131))))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e132
    e133)
    (Range.join
    e134
    e135))
    (Range.join
    (Range.join
    e136
    e137)
    (Range.join
    e138
    e139)))
    (Range.join
    (Range.join
    (Range.join
    e140
    e141)
    (Range.join
    e142
    e143))
    (Range.join
    (Range.join
    e144
    e145)
    (Range.join
    e146
    e147))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e148
    e149)
    (Range.join
    e150
    e151))
    (Range.join
    (Range.join
    e152
    e153)
    (Range.join
    e154
    e155)))
    (Range.join
    (Range.join
    (Range.join
    e156
    e157)
    (Range.join
    e158
    e159))
    (Range.join
    (Range.join
    e160
    e161)
    (Range.join
    e162
    (Range.join
    e163
    e164))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e165
    e166)
    (Range.join
    e167
    e168))
    (Range.join
    (Range.join
    e169
    e170)
    (Range.join
    e171
    e172)))
    (Range.join
    (Range.join
    (Range.join
    e173
    e174)
    (Range.join
    e175
    e176))
    (Range.join
    (Range.join
    e177
    e178)
    (Range.join
    e179
    e180))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e181
    e182)
    (Range.join
    e183
    e184))
    (Range.join
    (Range.join
    e185
    e186)
    (Range.join
    e187
    e188)))
    (Range.join
    (Range.join
    (Range.join
    e189
    e190)
    (Range.join
    e191
    e192))
    (Range.join
    (Range.join
    e193
    e194)
    (Range.join
    e195
    (Range.join
    e196
    e197)))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e198
    e199)
    (Range.join
    e200
    e201))
    (Range.join
    (Range.join
    e202
    e203)
    (Range.join
    e204
    e205)))
    (Range.join
    (Range.join
    (Range.join
    e206
    e207)
    (Range.join
    e208
    e209))
    (Range.join
    (Range.join
    e210
    e211)
    (Range.join
    e212
    e213))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e214
    e215)
    (Range.join
    e216
    e217))
    (Range.join
    (Range.join
    e218
    e219)
    (Range.join
    e220
    e221)))
    (Range.join
    (Range.join
    (Range.join
    e222
    e223)
    (Range.join
    e224
    e225))
    (Range.join
    (Range.join
    e226
    e227)
    (Range.join
    e228
    (Range.join
    e229
    e230))))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e231
    e232)
    (Range.join
    e233
    e234))
    (Range.join
    (Range.join
    e235
    e236)
    (Range.join
    e237
    e238)))
    (Range.join
    (Range.join
    (Range.join
    e239
    e240)
    (Range.join
    e241
    e242))
    (Range.join
    (Range.join
    e243
    e244)
    (Range.join
    e245
    e246))))
    (Range.join
    (Range.join
    (Range.join
    (Range.join
    e247
    e248)
    (Range.join
    e249
    e250))
    (Range.join
    (Range.join
    e251
    e252)
    (Range.join
    e253
    e254)))
    (Range.join
    (Range.join
    (Range.join
    e255
    e256)
    (Range.join
    e257
    e258))
    (Range.join
    (Range.join
    e259
    e260)
    (Range.join
    e261
    (Range.join
    e262
    e263)))))))))

end Comparison.Cover
