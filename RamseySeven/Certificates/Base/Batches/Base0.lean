import RamseySeven.Certificates.Base.BaseTest

/-! # Complementary pairs 0 through 127 -/

namespace RamseySeven.Base
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem v0 : Segment test 0 1 := Segment.unit (by decide +kernel)
private theorem v1 : Segment test 1 2 := Segment.unit (by decide +kernel)
private theorem v2 : Segment test 2 3 := Segment.unit (by decide +kernel)
private theorem v3 : Segment test 3 4 := Segment.unit (by decide +kernel)
private theorem v4 : Segment test 4 5 := Segment.unit (by decide +kernel)
private theorem v5 : Segment test 5 6 := Segment.unit (by decide +kernel)
private theorem v6 : Segment test 6 7 := Segment.unit (by decide +kernel)
private theorem v7 : Segment test 7 8 := Segment.unit (by decide +kernel)
private theorem v8 : Segment test 8 9 := Segment.unit (by decide +kernel)
private theorem v9 : Segment test 9 10 := Segment.unit (by decide +kernel)
private theorem v10 : Segment test 10 11 := Segment.unit (by decide +kernel)
private theorem v11 : Segment test 11 12 := Segment.unit (by decide +kernel)
private theorem v12 : Segment test 12 13 := Segment.unit (by decide +kernel)
private theorem v13 : Segment test 13 14 := Segment.unit (by decide +kernel)
private theorem v14 : Segment test 14 15 := Segment.unit (by decide +kernel)
private theorem v15 : Segment test 15 16 := Segment.unit (by decide +kernel)
private theorem v16 : Segment test 16 17 := Segment.unit (by decide +kernel)
private theorem v17 : Segment test 17 18 := Segment.unit (by decide +kernel)
private theorem v18 : Segment test 18 19 := Segment.unit (by decide +kernel)
private theorem v19 : Segment test 19 20 := Segment.unit (by decide +kernel)
private theorem v20 : Segment test 20 21 := Segment.unit (by decide +kernel)
private theorem v21 : Segment test 21 22 := Segment.unit (by decide +kernel)
private theorem v22 : Segment test 22 23 := Segment.unit (by decide +kernel)
private theorem v23 : Segment test 23 24 := Segment.unit (by decide +kernel)
private theorem v24 : Segment test 24 25 := Segment.unit (by decide +kernel)
private theorem v25 : Segment test 25 26 := Segment.unit (by decide +kernel)
private theorem v26 : Segment test 26 27 := Segment.unit (by decide +kernel)
private theorem v27 : Segment test 27 28 := Segment.unit (by decide +kernel)
private theorem v28 : Segment test 28 29 := Segment.unit (by decide +kernel)
private theorem v29 : Segment test 29 30 := Segment.unit (by decide +kernel)
private theorem v30 : Segment test 30 31 := Segment.unit (by decide +kernel)
private theorem v31 : Segment test 31 32 := Segment.unit (by decide +kernel)
private theorem v32 : Segment test 32 33 := Segment.unit (by decide +kernel)
private theorem v33 : Segment test 33 34 := Segment.unit (by decide +kernel)
private theorem v34 : Segment test 34 35 := Segment.unit (by decide +kernel)
private theorem v35 : Segment test 35 36 := Segment.unit (by decide +kernel)
private theorem v36 : Segment test 36 37 := Segment.unit (by decide +kernel)
private theorem v37 : Segment test 37 38 := Segment.unit (by decide +kernel)
private theorem v38 : Segment test 38 39 := Segment.unit (by decide +kernel)
private theorem v39 : Segment test 39 40 := Segment.unit (by decide +kernel)
private theorem v40 : Segment test 40 41 := Segment.unit (by decide +kernel)
private theorem v41 : Segment test 41 42 := Segment.unit (by decide +kernel)
private theorem v42 : Segment test 42 43 := Segment.unit (by decide +kernel)
private theorem v43 : Segment test 43 44 := Segment.unit (by decide +kernel)
private theorem v44 : Segment test 44 45 := Segment.unit (by decide +kernel)
private theorem v45 : Segment test 45 46 := Segment.unit (by decide +kernel)
private theorem v46 : Segment test 46 47 := Segment.unit (by decide +kernel)
private theorem v47 : Segment test 47 48 := Segment.unit (by decide +kernel)
private theorem v48 : Segment test 48 49 := Segment.unit (by decide +kernel)
private theorem v49 : Segment test 49 50 := Segment.unit (by decide +kernel)
private theorem v50 : Segment test 50 51 := Segment.unit (by decide +kernel)
private theorem v51 : Segment test 51 52 := Segment.unit (by decide +kernel)
private theorem v52 : Segment test 52 53 := Segment.unit (by decide +kernel)
private theorem v53 : Segment test 53 54 := Segment.unit (by decide +kernel)
private theorem v54 : Segment test 54 55 := Segment.unit (by decide +kernel)
private theorem v55 : Segment test 55 56 := Segment.unit (by decide +kernel)
private theorem v56 : Segment test 56 57 := Segment.unit (by decide +kernel)
private theorem v57 : Segment test 57 58 := Segment.unit (by decide +kernel)
private theorem v58 : Segment test 58 59 := Segment.unit (by decide +kernel)
private theorem v59 : Segment test 59 60 := Segment.unit (by decide +kernel)
private theorem v60 : Segment test 60 61 := Segment.unit (by decide +kernel)
private theorem v61 : Segment test 61 62 := Segment.unit (by decide +kernel)
private theorem v62 : Segment test 62 63 := Segment.unit (by decide +kernel)
private theorem v63 : Segment test 63 64 := Segment.unit (by decide +kernel)
private theorem v64 : Segment test 64 65 := Segment.unit (by decide +kernel)
private theorem v65 : Segment test 65 66 := Segment.unit (by decide +kernel)
private theorem v66 : Segment test 66 67 := Segment.unit (by decide +kernel)
private theorem v67 : Segment test 67 68 := Segment.unit (by decide +kernel)
private theorem v68 : Segment test 68 69 := Segment.unit (by decide +kernel)
private theorem v69 : Segment test 69 70 := Segment.unit (by decide +kernel)
private theorem v70 : Segment test 70 71 := Segment.unit (by decide +kernel)
private theorem v71 : Segment test 71 72 := Segment.unit (by decide +kernel)
private theorem v72 : Segment test 72 73 := Segment.unit (by decide +kernel)
private theorem v73 : Segment test 73 74 := Segment.unit (by decide +kernel)
private theorem v74 : Segment test 74 75 := Segment.unit (by decide +kernel)
private theorem v75 : Segment test 75 76 := Segment.unit (by decide +kernel)
private theorem v76 : Segment test 76 77 := Segment.unit (by decide +kernel)
private theorem v77 : Segment test 77 78 := Segment.unit (by decide +kernel)
private theorem v78 : Segment test 78 79 := Segment.unit (by decide +kernel)
private theorem v79 : Segment test 79 80 := Segment.unit (by decide +kernel)
private theorem v80 : Segment test 80 81 := Segment.unit (by decide +kernel)
private theorem v81 : Segment test 81 82 := Segment.unit (by decide +kernel)
private theorem v82 : Segment test 82 83 := Segment.unit (by decide +kernel)
private theorem v83 : Segment test 83 84 := Segment.unit (by decide +kernel)
private theorem v84 : Segment test 84 85 := Segment.unit (by decide +kernel)
private theorem v85 : Segment test 85 86 := Segment.unit (by decide +kernel)
private theorem v86 : Segment test 86 87 := Segment.unit (by decide +kernel)
private theorem v87 : Segment test 87 88 := Segment.unit (by decide +kernel)
private theorem v88 : Segment test 88 89 := Segment.unit (by decide +kernel)
private theorem v89 : Segment test 89 90 := Segment.unit (by decide +kernel)
private theorem v90 : Segment test 90 91 := Segment.unit (by decide +kernel)
private theorem v91 : Segment test 91 92 := Segment.unit (by decide +kernel)
private theorem v92 : Segment test 92 93 := Segment.unit (by decide +kernel)
private theorem v93 : Segment test 93 94 := Segment.unit (by decide +kernel)
private theorem v94 : Segment test 94 95 := Segment.unit (by decide +kernel)
private theorem v95 : Segment test 95 96 := Segment.unit (by decide +kernel)
private theorem v96 : Segment test 96 97 := Segment.unit (by decide +kernel)
private theorem v97 : Segment test 97 98 := Segment.unit (by decide +kernel)
private theorem v98 : Segment test 98 99 := Segment.unit (by decide +kernel)
private theorem v99 : Segment test 99 100 := Segment.unit (by decide +kernel)
private theorem v100 : Segment test 100 101 := Segment.unit (by decide +kernel)
private theorem v101 : Segment test 101 102 := Segment.unit (by decide +kernel)
private theorem v102 : Segment test 102 103 := Segment.unit (by decide +kernel)
private theorem v103 : Segment test 103 104 := Segment.unit (by decide +kernel)
private theorem v104 : Segment test 104 105 := Segment.unit (by decide +kernel)
private theorem v105 : Segment test 105 106 := Segment.unit (by decide +kernel)
private theorem v106 : Segment test 106 107 := Segment.unit (by decide +kernel)
private theorem v107 : Segment test 107 108 := Segment.unit (by decide +kernel)
private theorem v108 : Segment test 108 109 := Segment.unit (by decide +kernel)
private theorem v109 : Segment test 109 110 := Segment.unit (by decide +kernel)
private theorem v110 : Segment test 110 111 := Segment.unit (by decide +kernel)
private theorem v111 : Segment test 111 112 := Segment.unit (by decide +kernel)
private theorem v112 : Segment test 112 113 := Segment.unit (by decide +kernel)
private theorem v113 : Segment test 113 114 := Segment.unit (by decide +kernel)
private theorem v114 : Segment test 114 115 := Segment.unit (by decide +kernel)
private theorem v115 : Segment test 115 116 := Segment.unit (by decide +kernel)
private theorem v116 : Segment test 116 117 := Segment.unit (by decide +kernel)
private theorem v117 : Segment test 117 118 := Segment.unit (by decide +kernel)
private theorem v118 : Segment test 118 119 := Segment.unit (by decide +kernel)
private theorem v119 : Segment test 119 120 := Segment.unit (by decide +kernel)
private theorem v120 : Segment test 120 121 := Segment.unit (by decide +kernel)
private theorem v121 : Segment test 121 122 := Segment.unit (by decide +kernel)
private theorem v122 : Segment test 122 123 := Segment.unit (by decide +kernel)
private theorem v123 : Segment test 123 124 := Segment.unit (by decide +kernel)
private theorem v124 : Segment test 124 125 := Segment.unit (by decide +kernel)
private theorem v125 : Segment test 125 126 := Segment.unit (by decide +kernel)
private theorem v126 : Segment test 126 127 := Segment.unit (by decide +kernel)
private theorem v127 : Segment test 127 128 := Segment.unit (by decide +kernel)

theorem part0 : Segment test 0 128 :=
  (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v0
    v1)
    (Segment.join
    v2
    v3))
    (Segment.join
    (Segment.join
    v4
    v5)
    (Segment.join
    v6
    v7)))
    (Segment.join
    (Segment.join
    (Segment.join
    v8
    v9)
    (Segment.join
    v10
    v11))
    (Segment.join
    (Segment.join
    v12
    v13)
    (Segment.join
    v14
    v15))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v16
    v17)
    (Segment.join
    v18
    v19))
    (Segment.join
    (Segment.join
    v20
    v21)
    (Segment.join
    v22
    v23)))
    (Segment.join
    (Segment.join
    (Segment.join
    v24
    v25)
    (Segment.join
    v26
    v27))
    (Segment.join
    (Segment.join
    v28
    v29)
    (Segment.join
    v30
    v31)))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v32
    v33)
    (Segment.join
    v34
    v35))
    (Segment.join
    (Segment.join
    v36
    v37)
    (Segment.join
    v38
    v39)))
    (Segment.join
    (Segment.join
    (Segment.join
    v40
    v41)
    (Segment.join
    v42
    v43))
    (Segment.join
    (Segment.join
    v44
    v45)
    (Segment.join
    v46
    v47))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v48
    v49)
    (Segment.join
    v50
    v51))
    (Segment.join
    (Segment.join
    v52
    v53)
    (Segment.join
    v54
    v55)))
    (Segment.join
    (Segment.join
    (Segment.join
    v56
    v57)
    (Segment.join
    v58
    v59))
    (Segment.join
    (Segment.join
    v60
    v61)
    (Segment.join
    v62
    v63))))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v64
    v65)
    (Segment.join
    v66
    v67))
    (Segment.join
    (Segment.join
    v68
    v69)
    (Segment.join
    v70
    v71)))
    (Segment.join
    (Segment.join
    (Segment.join
    v72
    v73)
    (Segment.join
    v74
    v75))
    (Segment.join
    (Segment.join
    v76
    v77)
    (Segment.join
    v78
    v79))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v80
    v81)
    (Segment.join
    v82
    v83))
    (Segment.join
    (Segment.join
    v84
    v85)
    (Segment.join
    v86
    v87)))
    (Segment.join
    (Segment.join
    (Segment.join
    v88
    v89)
    (Segment.join
    v90
    v91))
    (Segment.join
    (Segment.join
    v92
    v93)
    (Segment.join
    v94
    v95)))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v96
    v97)
    (Segment.join
    v98
    v99))
    (Segment.join
    (Segment.join
    v100
    v101)
    (Segment.join
    v102
    v103)))
    (Segment.join
    (Segment.join
    (Segment.join
    v104
    v105)
    (Segment.join
    v106
    v107))
    (Segment.join
    (Segment.join
    v108
    v109)
    (Segment.join
    v110
    v111))))
    (Segment.join
    (Segment.join
    (Segment.join
    (Segment.join
    v112
    v113)
    (Segment.join
    v114
    v115))
    (Segment.join
    (Segment.join
    v116
    v117)
    (Segment.join
    v118
    v119)))
    (Segment.join
    (Segment.join
    (Segment.join
    v120
    v121)
    (Segment.join
    v122
    v123))
    (Segment.join
    (Segment.join
    v124
    v125)
    (Segment.join
    v126
    v127)))))))

end RamseySeven.Base
