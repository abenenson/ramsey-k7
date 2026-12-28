import RamseySeven.OrderEight.Coverage.Decks

/-! # Vertex extension checks -/

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

namespace Comparison.Cover

private theorem r0_0 : Range 0 (⟨1,0⟩ : Deck) deck1 0 1 :=
  fromCheck [h0_0] rfl (by decide +kernel)

theorem cover1 : Covers 1 deck1 :=
  next zero r0_0

private theorem r1_0 : Range 1 deck1 deck2 0 1 :=
  fromCheck [h1_0] rfl (by decide +kernel)

theorem cover2 : Covers 2 deck2 :=
  next cover1 r1_0

private theorem r2_0 : Range 2 deck2 deck3 0 2 :=
  fromCheck [h2_0, h2_1] rfl (by decide +kernel)

theorem cover3 : Covers 3 deck3 :=
  next cover2 r2_0

private theorem r3_0 : Range 3 deck3 deck4 0 4 :=
  fromCheck [h3_0, h3_1, h3_2, h3_3] rfl (by decide +kernel)

theorem cover4 : Covers 4 deck4 :=
  next cover3 r3_0

private theorem r4_0 : Range 4 deck4 deck5 0 11 :=
  fromCheck [h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8,
    h4_9, h4_10] rfl (by decide +kernel)

theorem cover5 : Covers 5 deck5 :=
  next cover4 r4_0

private theorem r5_0 : Range 5 deck5 deck6 0 12 :=
  fromCheck [h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
    h5_9, h5_10, h5_11] rfl (by decide +kernel)

private theorem r5_12 : Range 5 deck5 deck6 12 24 :=
  fromCheck [h5_12, h5_13, h5_14, h5_15, h5_16, h5_17, h5_18, h5_19, h5_20,
    h5_21, h5_22, h5_23] rfl (by decide +kernel)

private theorem r5_24 : Range 5 deck5 deck6 24 34 :=
  fromCheck [h5_24, h5_25, h5_26, h5_27, h5_28, h5_29, h5_30, h5_31, h5_32,
    h5_33] rfl (by decide +kernel)

theorem cover6 : Covers 6 deck6 :=
  next cover5 (Range.join
    r5_0
    (Range.join
    r5_12
    r5_24))

private theorem r6_0 : Range 6 deck6 deck7 0 12 :=
  fromCheck [h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8,
    h6_9, h6_10, h6_11] rfl (by decide +kernel)

private theorem r6_12 : Range 6 deck6 deck7 12 24 :=
  fromCheck [h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, h6_19, h6_20,
    h6_21, h6_22, h6_23] rfl (by decide +kernel)

private theorem r6_24 : Range 6 deck6 deck7 24 36 :=
  fromCheck [h6_24, h6_25, h6_26, h6_27, h6_28, h6_29, h6_30, h6_31, h6_32,
    h6_33, h6_34, h6_35] rfl (by decide +kernel)

private theorem r6_36 : Range 6 deck6 deck7 36 48 :=
  fromCheck [h6_36, h6_37, h6_38, h6_39, h6_40, h6_41, h6_42, h6_43, h6_44,
    h6_45, h6_46, h6_47] rfl (by decide +kernel)

private theorem r6_48 : Range 6 deck6 deck7 48 60 :=
  fromCheck [h6_48, h6_49, h6_50, h6_51, h6_52, h6_53, h6_54, h6_55, h6_56,
    h6_57, h6_58, h6_59] rfl (by decide +kernel)

private theorem r6_60 : Range 6 deck6 deck7 60 72 :=
  fromCheck [h6_60, h6_61, h6_62, h6_63, h6_64, h6_65, h6_66, h6_67, h6_68,
    h6_69, h6_70, h6_71] rfl (by decide +kernel)

private theorem r6_72 : Range 6 deck6 deck7 72 84 :=
  fromCheck [h6_72, h6_73, h6_74, h6_75, h6_76, h6_77, h6_78, h6_79, h6_80,
    h6_81, h6_82, h6_83] rfl (by decide +kernel)

private theorem r6_84 : Range 6 deck6 deck7 84 96 :=
  fromCheck [h6_84, h6_85, h6_86, h6_87, h6_88, h6_89, h6_90, h6_91, h6_92,
    h6_93, h6_94, h6_95] rfl (by decide +kernel)

private theorem r6_96 : Range 6 deck6 deck7 96 108 :=
  fromCheck [h6_96, h6_97, h6_98, h6_99, h6_100, h6_101, h6_102, h6_103, h6_104,
    h6_105, h6_106, h6_107] rfl (by decide +kernel)

private theorem r6_108 : Range 6 deck6 deck7 108 120 :=
  fromCheck [h6_108, h6_109, h6_110, h6_111, h6_112, h6_113, h6_114, h6_115, h6_116,
    h6_117, h6_118, h6_119] rfl (by decide +kernel)

private theorem r6_120 : Range 6 deck6 deck7 120 132 :=
  fromCheck [h6_120, h6_121, h6_122, h6_123, h6_124, h6_125, h6_126, h6_127, h6_128,
    h6_129, h6_130, h6_131] rfl (by decide +kernel)

private theorem r6_132 : Range 6 deck6 deck7 132 144 :=
  fromCheck [h6_132, h6_133, h6_134, h6_135, h6_136, h6_137, h6_138, h6_139, h6_140,
    h6_141, h6_142, h6_143] rfl (by decide +kernel)

private theorem r6_144 : Range 6 deck6 deck7 144 156 :=
  fromCheck [h6_144, h6_145, h6_146, h6_147, h6_148, h6_149, h6_150, h6_151, h6_152,
    h6_153, h6_154, h6_155] rfl (by decide +kernel)

theorem cover7 : Covers 7 deck7 :=
  next cover6 (Range.join
    (Range.join
    (Range.join
    r6_0
    (Range.join
    r6_12
    r6_24))
    (Range.join
    r6_36
    (Range.join
    r6_48
    r6_60)))
    (Range.join
    (Range.join
    r6_72
    (Range.join
    r6_84
    r6_96))
    (Range.join
    (Range.join
    r6_108
    r6_120)
    (Range.join
    r6_132
    r6_144))))

end Comparison.Cover
