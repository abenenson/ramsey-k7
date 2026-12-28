import RamseySeven.Certificates.Base.BaseTest

/-! # Complementary pairs 6144 through 6177 -/

namespace RamseySeven.Base
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem v6144 : Segment test 6144 6145 := Segment.unit (by decide +kernel)
private theorem v6145 : Segment test 6145 6146 := Segment.unit (by decide +kernel)
private theorem v6146 : Segment test 6146 6147 := Segment.unit (by decide +kernel)
private theorem v6147 : Segment test 6147 6148 := Segment.unit (by decide +kernel)
private theorem v6148 : Segment test 6148 6149 := Segment.unit (by decide +kernel)
private theorem v6149 : Segment test 6149 6150 := Segment.unit (by decide +kernel)
private theorem v6150 : Segment test 6150 6151 := Segment.unit (by decide +kernel)
private theorem v6151 : Segment test 6151 6152 := Segment.unit (by decide +kernel)
private theorem v6152 : Segment test 6152 6153 := Segment.unit (by decide +kernel)
private theorem v6153 : Segment test 6153 6154 := Segment.unit (by decide +kernel)
private theorem v6154 : Segment test 6154 6155 := Segment.unit (by decide +kernel)
private theorem v6155 : Segment test 6155 6156 := Segment.unit (by decide +kernel)
private theorem v6156 : Segment test 6156 6157 := Segment.unit (by decide +kernel)
private theorem v6157 : Segment test 6157 6158 := Segment.unit (by decide +kernel)
private theorem v6158 : Segment test 6158 6159 := Segment.unit (by decide +kernel)
private theorem v6159 : Segment test 6159 6160 := Segment.unit (by decide +kernel)
private theorem v6160 : Segment test 6160 6161 := Segment.unit (by decide +kernel)
private theorem v6161 : Segment test 6161 6162 := Segment.unit (by decide +kernel)
private theorem v6162 : Segment test 6162 6163 := Segment.unit (by decide +kernel)
private theorem v6163 : Segment test 6163 6164 := Segment.unit (by decide +kernel)
private theorem v6164 : Segment test 6164 6165 := Segment.unit (by decide +kernel)
private theorem v6165 : Segment test 6165 6166 := Segment.unit (by decide +kernel)
private theorem v6166 : Segment test 6166 6167 := Segment.unit (by decide +kernel)
private theorem v6167 : Segment test 6167 6168 := Segment.unit (by decide +kernel)
private theorem v6168 : Segment test 6168 6169 := Segment.unit (by decide +kernel)
private theorem v6169 : Segment test 6169 6170 := Segment.unit (by decide +kernel)
private theorem v6170 : Segment test 6170 6171 := Segment.unit (by decide +kernel)
private theorem v6171 : Segment test 6171 6172 := Segment.unit (by decide +kernel)
private theorem v6172 : Segment test 6172 6173 := Segment.unit (by decide +kernel)
private theorem v6173 : Segment test 6173 6174 := Segment.unit (by decide +kernel)
private theorem v6174 : Segment test 6174 6175 := Segment.unit (by decide +kernel)
private theorem v6175 : Segment test 6175 6176 := Segment.unit (by decide +kernel)
private theorem v6176 : Segment test 6176 6177 := Segment.unit (by decide +kernel)
private theorem v6177 : Segment test 6177 6178 := Segment.unit (by decide +kernel)

theorem part48 : Segment test 6144 6178 :=
  (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v6144
    v6145)
    (Segment.join
    v6146
    v6147))
    (Segment.join
    (Segment.join
    v6148
    v6149)
    (Segment.join
    v6150
    v6151)))
    (Segment.join
    (Segment.join
    (Segment.join
    v6152
    v6153)
    (Segment.join
    v6154
    v6155))
    (Segment.join
    (Segment.join
    v6156
    v6157)
    (Segment.join
    v6158
    (Segment.join
    v6159
    v6160)))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v6161
    v6162)
    (Segment.join
    v6163
    v6164))
    (Segment.join
    (Segment.join
    v6165
    v6166)
    (Segment.join
    v6167
    v6168)))
    (Segment.join
    (Segment.join
    (Segment.join
    v6169
    v6170)
    (Segment.join
    v6171
    v6172))
    (Segment.join
    (Segment.join
    v6173
    v6174)
    (Segment.join
    v6175
    (Segment.join
    v6176
    v6177))))))

end RamseySeven.Base
