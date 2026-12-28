import Math.FourCountBounds.Circuit
namespace ThreeFours.Batch
open ThreeFours.Tape
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000
def v0 := root 2 1 f
def v1 := der 4 f
def v2 := root 3 1 v1
def v3 := fact 4 f
def v4 := fact 3 v2
def v5 := der 6 v4
def v6 := add v3 v5
def v7 := der 2 v0
def v8 := fact 6 v4
def v9 := minus v1 f
def v10 := root 2 3 rep
def v11 := fact 9 v1
def v12 := add v2 f
def v13 := add f f
def v14 := der 9 v1
def v15 := div f dot
def v16 := add v1 v3
def v17 := mul f v1
def v18 := add v3 v3
def v19 := minus v3 f
def v20 := div v3 dot
def v21 := add f v1
def v22 := add v3 rep
def v23 := div v3 rep
def v24 := minus v3 dot
def v25 := add v3 dot
def v26 := add f v3
def v27 := add v0 v3
def v28 := power 3 f v2
def v29 := mul v2 v3
def v30 := minus v1 v10
def v31 := mul v1 v1
def v32 := div v8 v1
def v33 := mul f v3
def v34 := div v1 dot
def v35 := mul v5 dot
def v36 := fact 5 v9
def v37 := power 4 f f
def v38 := minus v5 v2
def v39 := add v7 v5
def v40 := add v2 v5
def v41 := mul dot rep
def v42 := add v1 v5
def v43 := minus v3 v7
def v44 := mul v4 v3
def v45 := mul dot dot
def v46 := div v8 f
def v47 := minus v7 dot
def v48 := add v1 v1
def v49 := minus v8 v3
def v50 := minus v8 f
def v51 := add f v8
def v52 := add v3 v8
def v53 := minus v3 v2
def v54 := mul v0 v5
def v55 := minus v3 v0
def v56 := der 7 v12
def v57 := mul v1 v3
def v58 := power 9 v0 v1
def v59 := minus v3 v10
def v60 := add v3 v10
def v61 := mul v11 rep
def v62 := div v8 v2
def v63 := minus v5 v3
def v64 := mul f f
def v65 := add f v5
def v66 := mul v2 f
def v67 := mul v8 dot
def v68 := mul v8 rep
def v69 := div v8 v0
def v70 := mul f v5
def v71 := minus v8 v0
def v72 := minus v14 v5
def v73 := minus v72 v4
def v74 := add v7 dot
def v75 := power 3 dot v2
def v76 := mul v11 dot
def v77 := add v1 v76
def v78 := add v8 v5
def v79 := div v8 rep
def v80 := root 17 1 v6
def v81 := minus v8 v5
def v82 := div v8 dot
def v83 := mul v8 v10
def v84 := minus v8 v1
def v85 := minus v7 rep
def v86 := div v11 v8
def v87 := minus v5 f
def v88 := add v4 v5
def v89 := mul v3 v3
def v90 := fact 7 v12
def v91 := minus v5 v7
def v92 := add dot rep
def v93 := div v11 v3
def v94 := add v0 dot
def v95 := fact 26 v27
def v96 := fact 24 v3
def v97 := add dot v10
def v98 := minus v2 dot
def v99 := power 3 v1 v2
def v100 := mul v2 v5
def v101 := minus v5 v0
def v102 := div dot rep
def v103 := add rep rep
def v104 := div v8 v10
def v105 := mul v4 v5
def v106 := add dot dot
def v107 := add v2 dot
def v108 := minus f dot
def v109 := mul f v8
def v110 := power 4 v4 f
def v111 := add v7 rep
def v112 := add v0 v5
def v113 := add v0 v8
def v114 := minus v0 rep
def v115 := div v11 rep
def v116 := mul v0 v8
def v117 := add v0 v1
def v118 := minus v8 v4
def v119 := minus v8 v2
def v120 := add v2 v8
def v121 := add v4 v8
def v122 := minus v4 dot
def v123 := div v8 v11
def v124 := minus v5 v4
def v125 := minus v8 rep
def v126 := add v8 rep
def v127 := mul v1 v5
def v128 := fact 8 v13
def v129 := add v4 dot
def v130 := add v0 rep
def v131 := minus v8 dot
def v132 := add v8 dot
def v133 := minus v2 rep
def v134 := mul v2 v8
def v135 := mul v3 v8
def v136 := add v7 v8
def v137 := power 4 v1 f
def v138 := minus v1 dot
def v139 := minus v5 v10
def v140 := add v5 v10
def v141 := minus f v10
def v142 := mul rep v10
def v143 := add v2 rep
def v144 := add v1 dot
def v145 := minus f rep
def v146 := add v2 v10
def v147 := div v5 dot
def v148 := mul dot v10
def v149 := mul v3 v5
def v150 := minus v3 v1
def v151 := power 6 f v4
def v152 := power 3 v3 v2
def v153 := mul rep rep
def v154 := minus v4 v10
def v155 := minus v4 rep
def v156 := mul v4 v8
def v157 := minus v8 v7
def v158 := add v4 rep
def v159 := add v4 v10
def v160 := div v14 v3
def v161 := minus v1 rep
def v162 := mul v1 v8
def v163 := minus v8 v10
def v164 := add v8 v10
def v165 := add v7 v3
def v166 := add v1 rep
def v167 := add v1 v10
def v168 := add v4 v3
def v169 := power 9 v2 v1
def v170 := fact 21 v53
def v171 := div v11 v2
def v172 := der 8 v13
def v173 := div v5 rep
def v174 := minus v11 v8
def v175 := minus v11 v3
def v176 := add v3 v11
def v177 := add v8 v11
def v178 := minus v3 rep
def v179 := fact 13 v21
def v180 := mul v2 v1
def v181 := fact 27 v180
def v182 := mul v8 v5
def v183 := power 2 v8 v0
def v184 := minus v14 v0
def v185 := add f v14
def v186 := div v11 f
def v187 := power 6 v4 v4
def v188 := power 2 v5 v0
def v189 := power 4 dot f
def v190 := div v14 dot
def v191 := div v3 v11
def v192 := power 4 v3 f
def v193 := div v14 f
def v194 := minus v14 v8
def v195 := minus v14 v3
def v196 := minus v14 f
def v197 := add v3 v14
def v198 := add v8 v14
def v199 := mul v2 v14
def v200 := div v11 dot
def v201 := add v5 v14
def v202 := div v11 v0
def v203 := div v3 v14
def v204 := minus v14 v4
def v205 := mul v14 dot
def v206 := add v1 v14
def v207 := fact 11 v117
def v208 := minus v11 v14
def v209 := div v11 v4
def v210 := div v14 rep
def v211 := div v14 v0
def v212 := add v0 v14
def v213 := minus v5 dot
def v214 := add v5 dot
def v215 := fact 267 v112
def v216 := fact 265 v5
def v217 := add f v10
def v218 := mul v5 rep
def v219 := minus v11 f
def v220 := add f v11
def v221 := mul v0 v14
def v222 := power 9 f v1
def v223 := mul v11 v10
def v224 := minus v11 v1
def v225 := add v1 v11
def v226 := add v11 v14
def v227 := mul v5 v10
def v228 := minus v14 v1
def v229 := minus v11 v5
def v230 := add v5 v11
def v231 := der 10 v15
def v232 := fact 10 v15
def v233 := div v14 v10
def v234 := power 6 v1 v4
def v235 := mul f v14
def v236 := minus v11 v0
def v237 := add v0 v11
def v238 := minus v5 rep
def v239 := add v5 rep
def v240 := fact 20 v19
def v241 := minus v14 v2
def v242 := add v2 v14
def v243 := add v4 v14
def v244 := div v5 v10
def v245 := minus v14 rep
def v246 := add v14 rep
def v247 := minus v14 dot
def v248 := add v14 dot
def v249 := add v7 v14
def v250 := div v11 v10
def v251 := power 9 v4 v1
def v252 := mul v4 v14
def v253 := mul f v11
def v254 := fact 28 v26
def v255 := fact 722 v113
def v256 := fact 720 v8
def v257 := mul v1 v14
def v258 := fact 12 v66
def v259 := mul v0 v11
def v260 := minus v11 v4
def v261 := minus v11 v2
def v262 := add v2 v11
def v263 := add v4 v11
def v264 := minus v14 v7
def v265 := minus v11 rep
def v266 := add v11 rep
def v267 := minus v2 v10
def v268 := minus v11 dot
def v269 := add v11 dot
def v270 := mul v2 v11
def v271 := minus v11 v7
def v272 := add v7 v11
def v273 := minus v14 v10
def v274 := add v10 v14
def v275 := div dot v14
def v276 := div v10 v14
def part1_0 : List ℕ := [1,2,3,4,6,9,24,265,720,133496,362880]
theorem up_part1_0 : Upper 1 part1_0 :=
  checked 1 part1_0 [der 2 v0,v0,root 3 1 v1,f,fact 3 v2,v1,v3,v5,v8,v14,v11] (by decide +kernel)
def entries1 := part1_0
theorem upper1 : Upper 1 entries1 := up_part1_0
#print axioms upper1
def part2_0 : List ℕ := [5,7,8,10,11,12,13,15,16,17,18,20,21,22,23,25,26,27,28,30,33,36,44,48,54,60,64,72,80,81]
theorem up_part2_0 : Upper 2 part2_0 :=
  checked 2 part2_0 [minus v1 f,add v2 f,add f f,div f dot,add v0 v1,mul v2 f,add f v1,minus v3 v1,mul f f,root 17 1 v6,add v1 v1,minus v3 f,minus v3 v2,minus v3 v0,minus v3 v7,add v7 v3,add v0 v3,mul v2 v1,add f v3,add v4 v3,add v1 v3,mul f v1,pair,add v3 v3,div v3 rep,div v3 dot,power 3 f v2,mul v2 v3,div v8 v1,mul v1 v1] (by decide +kernel)
def part2_1 : List ℕ := [96,106,120,144,180,216,240,241,256,259,261,262,263,264,266,267,268,269,271,274,288,289,320,360,455,480,504,512,530,576]
theorem up_part2_1 : Upper 2 part2_1 :=
  checked 2 part2_1 [mul f v3,mul v5 dot,fact 5 v9,mul v4 v3,div v8 f,mul v1 v3,div v8 v2,minus v5 v3,power 4 f f,minus v5 v4,minus v5 f,minus v5 v2,minus v5 v0,minus v5 v7,add v7 v5,add v0 v5,add v2 v5,add f v5,add v4 v5,add v1 v5,mul v8 dot,v6,mul v8 rep,div v8 v0,minus v8 v5,mul v8 v10,div v11 v8,power 9 v0 v1,mul v0 v5,mul v3 v3] (by decide +kernel)
def part2_2 : List ℕ := [696,711,714,716,717,718,719,721,722,723,724,726,729,744,795,985,1060,1080,1296,1440,1590,1620,1800,1854,2160,2385,2880,4096,4320,5040]
theorem up_part2_2 : Upper 2 part2_2 :=
  checked 2 part2_2 [minus v8 v3,minus v8 v1,minus v8 v4,minus v8 f,minus v8 v2,minus v8 v0,minus v8 v7,add v7 v8,add v0 v8,add v2 v8,add f v8,add v4 v8,power 3 v1 v2,add v3 v8,mul v2 v5,add v8 v5,mul f v5,div v8 v10,power 4 v4 f,mul v0 v8,mul v4 v5,div v8 rep,div v8 dot,der 7 v12,mul v2 v8,mul v1 v5,mul f v8,power 6 f v4,mul v4 v8,fact 7 v12] (by decide +kernel)
def part2_3 : List ℕ := [6360,6480,6561,13824,14833,15120,17280,19683,33374,40320,46656,60480,66748,70225,90720,120960,132776,133231,133472,133487,133490,133492,133493,133494,133495,133497,133498,133499,133500,133502]
theorem up_part2_3 : Upper 2 part2_3 :=
  checked 2 part2_3 [mul v3 v5,mul v1 v8,power 4 v1 f,power 3 v3 v2,der 8 v13,div v11 v3,mul v3 v8,power 9 v2 v1,div v14 f,fact 8 v13,power 6 v4 v4,div v11 v4,div v14 v0,power 2 v5 v0,div v11 f,div v11 v2,minus v14 v8,minus v14 v5,minus v14 v3,minus v14 v1,minus v14 v4,minus v14 f,minus v14 v2,minus v14 v0,minus v14 v7,add v7 v14,add v0 v14,add v2 v14,add f v14,add v4 v14] (by decide +kernel)
def part2_4 : List ℕ := [133505,133520,133761,134216,145152,161280,181440,190800,200244,229384,241920,262144,266992,300366,331776,333740,362160,362615,362856,362871,362874,362876,362877,362878,362879,362881,362882,362883,362884,362886]
theorem up_part2_4 : Upper 2 part2_4 :=
  checked 2 part2_4 [add v1 v14,add v3 v14,add v5 v14,add v8 v14,mul v11 dot,mul v11 rep,div v11 v0,mul v8 v5,div v14 v10,minus v11 v14,mul v11 v10,power 9 f v1,mul v0 v14,div v14 rep,power 4 v3 f,div v14 dot,minus v11 v8,minus v11 v5,minus v11 v3,minus v11 v1,minus v11 v4,minus v11 f,minus v11 v2,minus v11 v0,minus v11 v7,add v7 v11,add v0 v11,add v2 v11,add f v11,add v4 v11] (by decide +kernel)
def part2_5 : List ℕ := [362889,362904,363145,363600,400488,496376,518400,531441,533984,544320,725760,800976,816480,907200,1088640,1201464,1334961,1451520]
theorem up_part2_5 : Upper 2 part2_5 :=
  checked 2 part2_5 [add v1 v11,add v3 v11,add v5 v11,add v8 v11,mul v2 v14,add v11 v14,power 2 v8 v0,power 6 v1 v4,mul f v14,div v11 v10,mul v0 v11,mul v4 v14,div v11 rep,div v11 dot,mul v2 v11,mul v1 v14,der 10 v15,mul f v11] (by decide +kernel)
def entries2 := ((part2_0 ++ (part2_1 ++ part2_2)) ++ (part2_3 ++ (part2_4 ++ part2_5)))
theorem upper2 : Upper 2 entries2 := ((up_part2_0 |>.join (up_part2_1 |>.join up_part2_2)) |>.join (up_part2_3 |>.join (up_part2_4 |>.join up_part2_5)))
#print axioms upper2
def part3_0 : List ℕ := [14,19,29,31,32,34,35,37,38,39,40,41,42,43,45,46,47,49,50,51,52,53,55,56,57,58,59,61,62,63]
theorem up_part3_0 : Upper 3 part3_0 :=
  checked 3 part3_0 [add f v15,add v1 v15,minus v16 f,minus v16 v0,mul f v13,add v3 v15,minus pair v1,add f v16,add v0 v17,minus v18 v1,minus pair f,minus pair v2,minus pair v0,minus pair v7,add v7 pair,add v0 pair,add v2 pair,add v7 v18,div v19 dot,minus v20 v1,mul f v21,add v1 pair,div v22 rep,minus v20 f,add v1 v18,add f v23,div v24 dot,div v25 dot,add v0 v20,div v26 rep] (by decide +kernel)
def part3_1 : List ℕ := [65,66,67,68,69,70,71,73,74,75,76,77,78,79,82,83,84,85,86,87,88,89,90,92,93,94,95,97,98,99]
theorem up_part3_1 : Upper 3 part3_1 :=
  checked 3 part3_1 [div v27 dot,div pair v10,add v2 v28,add v3 pair,add v1 v20,div v26 dot,minus v29 v7,add v1 v28,add v0 v29,mul v1 v30,add f v29,minus v31 f,add v3 v23,minus v31 v0,add v7 v31,add v0 v31,add v3 v20,add f v31,add v4 v32,minus v33 v1,mul v0 pair,add v1 v32,mul f v34,minus v33 f,minus v33 v2,minus v33 v0,minus v33 v7,add v7 v33,add v0 v33,div pair rep] (by decide +kernel)
def part3_2 : List ℕ := [100,102,103,104,105,107,108,109,110,111,112,114,115,116,117,118,119,121,122,123,124,125,126,128,129,130,131,132,133,134]
theorem up_part3_2 : Upper 3 part3_2 :=
  checked 3 part3_2 [add f v33,add v4 v33,minus v35 v2,mul f v27,add v1 v33,add v7 v35,div v18 rep,add v2 v35,div pair dot,minus v36 v1,mul f v26,minus v36 v4,add v1 v35,minus v36 f,mul v1 v21,minus v36 v0,minus v36 v7,add v7 v36,add v0 v36,add v2 v36,add f v36,power 3 v9 v2,add v4 v36,div v37 v0,add v1 v36,add v3 v35,div v38 v0,mul v2 pair,div v39 v0,div v40 v0] (by decide +kernel)
def part3_3 : List ℕ := [135,137,138,140,141,142,143,145,146,147,148,150,153,156,159,160,162,168,169,171,174,176,177,178,179,181,182,183,184,185]
theorem up_part3_3 : Upper 3 part3_3 :=
  checked 3 part3_3 [div v3 v41,div v42 v0,mul v4 v43,minus v44 f,minus v44 v2,minus v44 v0,minus v44 v7,minus v5 v36,add v0 v44,add v2 v44,add f v44,div v3 v45,add v1 v44,minus v46 v3,mul v5 v47,div v28 dot,mul v1 v48,mul v3 v12,power 2 v21 v0,minus v46 v1,div v49 f,mul f pair,minus v46 v2,minus v46 v0,div v50 f,div v51 f,add v0 v46,add v2 v46,add f v46,minus v5 v32] (by decide +kernel)
def part3_4 : List ℕ := [186,189,190,192,193,198,200,201,204,205,206,207,208,210,211,212,213,214,215,217,218,219,220,221,222,224,225,229,231,232]
theorem up_part3_4 : Upper 3 part3_4 :=
  checked 3 part3_4 [div v52 f,mul v1 v53,minus v8 v54,mul v3 v13,minus v5 v29,mul v1 v55,mul v3 v30,minus v5 v28,add v3 v46,minus v5 v20,div v56 v1,minus v57 v1,minus v8 v58,mul v1 v59,minus v5 v23,minus v57 f,minus v57 v2,minus v57 v0,minus v57 v7,add v7 v57,add v0 v57,add v2 v57,add f v57,minus v5 pair,mul v1 v60,div v61 v8,add v1 v57,minus v5 v17,minus v62 v1,minus v37 v3] (by decide +kernel)
def part3_5 : List ℕ := [234,235,236,237,238,239,242,243,244,245,246,247,248,249,250,252,253,254,255,257,258,260,270,272,273,275,276,277,278,279]
theorem up_part3_5 : Upper 3 part3_5 :=
  checked 3 part3_5 [mul v1 v27,minus v63 v4,minus v62 f,minus v63 f,minus v63 v2,minus v63 v0,add v7 v63,power 5 v2 v9,add f v62,add f v63,add v4 v62,minus v37 v1,div v52 v2,minus v5 v64,minus v37 v4,minus v37 f,minus v37 v2,minus v37 v0,minus v37 v7,add v7 v37,add v0 v37,add f v37,div v36 rep,minus v42 v0,add f v65,add v5 v15,add v0 v42,add v5 v66,add f v42,minus v67 v1] (by decide +kernel)
def part3_6 : List ℕ := [280,281,282,283,284,285,286,287,290,291,292,293,294,295,296,297,298,300,301,309,311,312,313,314,316,317,318,319,321,322]
theorem up_part3_6 : Upper 3 part3_6 :=
  checked 3 part3_6 [add v3 v37,add v5 v64,minus v67 v4,add v1 v42,minus v67 f,minus v6 f,minus v67 v0,minus v6 v0,add v0 v67,add v0 v6,add f v67,add f v6,add v4 v67,add v4 v6,minus v68 v3,mul v1 v16,add v1 v6,div v36 dot,add v5 v17,add v5 pair,minus v68 v1,mul v3 v21,add v3 v6,minus v68 v4,minus v68 f,minus v68 v2,minus v68 v0,add v5 v23,add v7 v68,add v0 v68] (by decide +kernel)
def part3_7 : List ℕ := [323,324,325,326,329,336,337,340,343,344,345,346,348,351,354,356,357,358,359,361,362,363,364,365,366,369,371,372,375,381]
theorem up_part3_7 : Upper 3 part3_7 :=
  checked 3 part3_7 [add v2 v68,mul f v31,add v5 v20,add v4 v68,add v1 v68,minus v69 v3,add v5 v29,minus v70 v8,power 3 v12 v2,add v3 v68,add v5 v32,add v5 v31,div v49 v0,minus v69 v1,minus v69 v4,minus v69 f,minus v69 v2,div v50 v0,div v71 v0,add v5 v33,div v51 v0,add v2 v69,add f v69,root 365 1 v73,add v4 v69,add v1 v69,mul v5 v74,div v52 v0,div v3 v75,root 381 1 v77] (by decide +kernel)
def part3_8 : List ℕ := [384,385,393,394,396,399,400,402,405,408,409,411,424,431,432,441,444,445,446,449,450,451,452,453,454,456,457,458,459,461]
theorem up_part3_8 : Upper 3 part3_8 :=
  checked 3 part3_8 [mul f v33,add v5 v36,div v38 v10,mul dot v78,mul v1 pair,div v39 v10,power 2 v19 v0,div v40 v10,div v79 f,mul v3 v80,add v5 v44,div v42 v10,mul f v35,minus v81 v3,mul v1 v18,power 2 v53 v0,triple,add v5 v46,minus v81 v1,minus v81 v4,div v82 f,minus v81 f,minus v81 v2,minus v81 v0,minus v81 v7,minus v83 v3,add v0 v81,add v2 v81,add f v81,add v4 v81] (by decide +kernel)
def part3_9 : List ℕ := [464,471,474,476,477,478,479,481,482,483,484,486,488,489,495,496,498,500,501,502,503,505,506,507,508,509,510,511,513,514]
theorem up_part3_9 : Upper 3 part3_9 :=
  checked 3 part3_9 [minus v8 v37,minus v83 v1,mul v10 v84,minus v83 f,div v5 v85,minus v83 v0,minus v83 v7,add v5 v57,mul v0 v63,add v2 v83,power 2 v55 v0,mul v1 v23,minus v58 v3,add v1 v83,minus v86 v1,mul v10 v52,minus v86 v4,minus v86 f,minus v86 v2,minus v86 v0,minus v58 v1,add v7 v86,minus v58 v4,add v2 v86,minus v58 f,minus v58 v2,minus v58 v0,minus v58 v7,add v7 v58,add v0 v58] (by decide +kernel)
def part3_10 : List ℕ := [515,516,518,521,522,524,526,527,528,529,531,532,533,534,536,538,539,540,542,548,552,553,554,560,567,570,572,573,574,575]
theorem up_part3_10 : Upper 3 part3_10 :=
  checked 3 part3_10 [add v2 v58,add f v58,add v4 v58,add v1 v58,mul v0 v87,mul v0 v38,minus v54 f,minus v54 v2,mul v3 v55,power 2 v43 v0,add v7 v54,add v0 v54,add v2 v54,add f v54,add v3 v58,mul v0 v65,add v1 v54,mul v1 v20,mul v0 v88,mul v0 v42,minus v89 v3,add v5 v67,add v3 v54,div v90 v1,minus v89 v1,minus v89 v4,minus v89 f,minus v89 v2,minus v89 v0,minus v89 v7] (by decide +kernel)
def part3_11 : List ℕ := [577,578,579,580,582,585,592,594,600,603,608,614,618,624,625,630,636,639,640,648,650,655,656,660,665,666,670,672,675,676]
theorem up_part3_11 : Upper 3 part3_11 :=
  checked 3 part3_11 [add v7 v89,add v0 v89,add v2 v89,add f v89,add v4 v89,add v1 v89,mul v3 v60,div v91 rep,add v3 v89,div v40 rep,mul v8 v92,minus v8 v35,div v56 v2,mul v3 v27,power 4 v9 f,div v93 v3,mul v5 v94,minus v8 v31,div v37 dot,mul v2 v57,div v95 v96,div v38 dot,minus v8 v28,minus v8 v20,div v39 dot,minus v8 v23,div v40 dot,mul v3 v26,div v8 v97,minus v8 pair] (by decide +kernel)
def part3_12 : List ℕ := [684,685,687,689,690,692,693,694,695,697,698,699,700,702,703,704,705,707,708,709,710,712,713,715,725,727,728,730,731,732]
theorem up_part3_12 : Upper 3 part3_12 :=
  checked 3 part3_12 [minus v8 v17,div v42 dot,minus v49 v1,mul v5 v98,minus v49 v4,minus v49 f,minus v49 v2,minus v49 v0,minus v49 v7,add v7 v49,add v0 v49,add v2 v49,add f v49,minus v84 v1,minus v8 v80,minus v8 v64,minus v99 v3,minus v84 f,minus v8 v66,minus v84 v0,minus v8 v15,minus v50 f,add v0 v84,add f v84,minus v99 f,minus v99 v0,add f v51,add v8 v15,add v0 v99,add v2 v99] (by decide +kernel)
def part3_13 : List ℕ := [733,735,736,737,738,740,741,742,743,745,746,747,748,750,753,756,764,768,769,771,774,777,780,783,784,786,789,791,792,793]
theorem up_part3_13 : Upper 3 part3_13 :=
  checked 3 part3_13 [add f v99,minus v52 v1,add v8 v64,add v8 v80,add v1 v99,minus v52 f,minus v52 v2,minus v52 v0,minus v52 v7,add v7 v52,add v0 v52,add v2 v52,add f v52,add v4 v52,add v3 v99,add v8 v17,add v8 pair,mul v2 v37,add v5 v86,minus v100 v3,add v8 v23,add v5 v58,add v8 v20,mul v2 v87,power 2 v26 v0,minus v100 v1,mul v2 v101,minus v100 f,mul v3 v16,minus v100 v0] (by decide +kernel)
def part3_14 : List ℕ := [794,796,797,798,799,800,801,804,807,810,813,815,816,819,822,824,826,840,841,864,867,870,900,901,910,927,936,954,960,961]
theorem up_part3_14 : Upper 3 part3_14 :=
  checked 3 part3_14 [minus v100 v7,add v7 v100,add v0 v100,mul v2 v39,add f v100,div v8 v102,add v8 v31,add v1 v100,mul v2 v65,div v8 v103,mul v2 v88,minus v104 v5,add v8 v33,add v3 v100,mul v2 v42,mul rep v56,add v8 v35,add v8 v36,add v5 v89,mul f v57,mul v2 v6,minus v105 v8,div v8 v106,mul v5 v107,mul v0 v81,div v56 v0,add v8 v57,mul v5 v108,div v109 v2,minus v78 v3] (by decide +kernel)
def part3_15 : List ℕ := [964,976,979,981,982,983,984,986,987,988,989,991,994,1000,1008,1009,1024,1031,1036,1040,1044,1048,1051,1052,1054,1056,1057,1058,1059,1061]
theorem up_part3_15 : Upper 3 part3_15 :=
  checked 3 part3_15 [mul f v63,add v8 v37,minus v78 v4,minus v78 f,minus v78 v2,minus v78 v0,minus v78 v7,add v7 v78,add v0 v78,add v2 v78,add f v78,add v4 v78,add v5 v99,power 3 v15 v2,mul v8 v74,add v3 v78,mul f v37,minus v110 v5,minus v70 v3,mul v8 v111,mul f v87,mul f v38,minus v70 v1,mul f v101,minus v70 v4,mul v3 pair,minus v70 v2,minus v70 v0,minus v70 v7,add v7 v70] (by decide +kernel)
def part3_16 : List ℕ := [1062,1063,1064,1066,1068,1069,1071,1072,1074,1076,1077,1078,1079,1081,1082,1083,1084,1086,1089,1096,1104,1116,1120,1134,1152,1156,1166,1175,1200,1224]
theorem up_part3_16 : Upper 3 part3_16 :=
  checked 3 part3_16 [add v0 v70,add v2 v70,add f v70,add v4 v70,mul f v112,add v1 v70,minus v104 v1,mul f v40,div v50 v10,mul f v65,div v71 v10,minus v104 v0,minus v104 v7,add v7 v104,add v0 v104,div v113 v10,add v3 v70,div v51 v10,power 2 v16 v0,mul f v42,add v3 v104,div v52 v10,mul v8 v114,div v115 v8,mul v3 v18,mul f v6,mul v5 mixedF,minus v116 v5,div v8 v47,add v8 v86] (by decide +kernel)
def part3_17 : List ℕ := [1232,1236,1250,1260,1272,1280,1287,1290,1292,1293,1294,1295,1297,1298,1299,1300,1302,1305,1320,1325,1331,1345,1355,1365,1392,1416,1422,1428,1431,1432]
theorem up_part3_17 : Upper 3 part3_17 :=
  checked 3 part3_17 [add v8 v58,mul v10 v56,add v8 v54,div v90 f,minus v110 v3,div v58 dot,minus v110 v1,minus v110 v4,minus v110 f,minus v110 v2,minus v110 v0,minus v110 v7,add v7 v110,add v0 v110,add v2 v110,add f v110,add v4 v110,add v1 v110,add v3 v110,mul v5 v9,power 3 v117 v2,add v5 v104,minus v79 v5,mul v2 v81,mul v0 v49,minus v116 v3,mul v0 v84,mul v0 v118,minus v116 v1,mul v0 v50] (by decide +kernel)
def part3_18 : List ℕ := [1434,1436,1437,1438,1439,1441,1442,1443,1444,1446,1448,1449,1452,1458,1464,1484,1488,1512,1515,1535,1536,1554,1561,1566,1572,1578,1581,1584,1586,1587]
theorem up_part3_18 : Upper 3 part3_18 :=
  checked 3 part3_18 [mul v0 v119,minus v116 f,minus v116 v2,minus v116 v0,minus v116 v7,add v7 v116,add v0 v116,add v2 v116,add f v116,mul v0 v120,mul v0 v51,add v1 v116,mul v0 v121,mul v0 v99,add v3 v116,mul v5 v122,mul v0 v52,div v2 v123,add v8 v100,minus v82 v5,mul v4 v37,mul v4 v124,add v5 v110,div v49 rep,mul v4 v38,mul v4 v101,minus v105 v1,mul v4 v91,minus v105 f,minus v105 v2] (by decide +kernel)
def part3_19 : List ℕ := [1588,1589,1591,1592,1593,1594,1596,1599,1602,1608,1611,1614,1616,1617,1618,1619,1621,1622,1623,1624,1626,1629,1644,1665,1674,1680,1696,1705,1728,1734]
theorem up_part3_19 : Upper 3 part3_19 :=
  checked 3 part3_19 [minus v105 v0,minus v56 v5,add v7 v105,add v0 v105,add v2 v105,add f v105,minus v79 v3,add v1 v105,mul v4 v112,mul v4 v40,div v50 rep,mul v4 v65,minus v79 f,minus v79 v2,minus v79 v0,div v125 rep,div v126 rep,add v0 v79,add v2 v79,add f v79,add v4 v79,div v51 rep,add v3 v79,minus v127 v8,div v52 rep,div v128 v3,mul v5 v129,add v5 v116,mul v2 v89,mul v4 v6] (by decide +kernel)
def part3_20 : List ℕ := [1740,1760,1776,1780,1785,1790,1791,1794,1795,1796,1797,1798,1799,1801,1802,1803,1804,1805,1806,1809,1810,1815,1820,1824,1830,1840,1845,1848,1850,1851]
theorem up_part3_20 : Upper 3 part3_20 :=
  checked 3 part3_20 [div v49 dot,mul v8 v130,minus v82 v3,add v8 v70,div v118 dot,div v50 dot,minus v82 v1,minus v82 v4,div v71 dot,minus v82 f,minus v82 v2,minus v82 v0,div v131 dot,div v132 dot,add v0 v82,add v2 v82,add f v82,div v113 dot,add v4 v82,add v1 v82,div v51 dot,div v121 dot,mul f v81,add v3 v82,minus v56 v3,mul v8 v133,minus v56 v1,minus v56 v4,minus v56 f,minus v56 v2] (by decide +kernel)
def part3_21 : List ℕ := [1852,1853,1855,1856,1857,1858,1860,1863,1872,1878,1885,1895,1920,1936,1944,1970,2016,2048,2065,2088,2119,2120,2133,2136,2142,2148,2151,2154,2156,2157]
theorem up_part3_21 : Upper 3 part3_21 :=
  checked 3 part3_21 [minus v56 v0,minus v56 v7,add v7 v56,add v0 v56,add v2 v56,add f v56,div v52 dot,add v1 v56,mul v8 v98,add v3 v56,add v5 v79,minus v134 v5,div v135 v1,power 2 pair v0,mul v1 v57,mul v0 v78,mul dot v90,mul f v58,add v5 v82,mul v2 v49,add v5 v56,mul v5 v13,mul v2 v84,minus v134 v3,mul v2 v118,mul v2 v50,minus v134 v1,mul v2 v71,minus v134 f,minus v134 v2] (by decide +kernel)
def part3_22 : List ℕ := [2158,2159,2161,2162,2163,2164,2166,2169,2172,2178,2184,2187,2197,2232,2240,2279,2304,2310,2331,2340,2349,2358,2361,2367,2376,2379,2381,2382,2383,2384]
theorem up_part3_22 : Upper 3 part3_22 :=
  checked 3 part3_22 [minus v134 v0,minus v134 v7,add v7 v134,add v0 v134,mul v2 v136,add f v134,mul v2 v113,mul v1 v63,mul v2 v51,mul v2 v121,add v3 v134,div v137 v2,power 3 v21 v2,mul v2 v52,mul rep v90,mul v5 v138,mul v1 v37,add v8 v105,mul v1 v124,add v8 v79,mul v1 v87,mul v1 v38,minus v127 v3,mul v1 v101,minus v127 v1,mul v1 v139,minus v127 f,minus v127 v2,minus v127 v0,minus v127 v7] (by decide +kernel)
def part3_23 : List ℕ := [2386,2387,2388,2389,2391,2394,2400,2401,2403,2409,2412,2421,2425,2430,2439,2448,2466,2480,2491,2520,2544,2560,2574,2592,2601,2615,2640,2650,2700,2730]
theorem up_part3_23 : Upper 3 part3_23 :=
  checked 3 part3_23 [add v7 v127,add v0 v127,add v2 v127,add f v127,mul v1 v140,add v1 v127,mul v8 v141,power 4 v12 f,mul v1 v112,add v3 v127,mul v1 v40,mul v1 v65,add v5 v134,div v8 v142,mul v1 v88,mul v8 v107,mul v1 v42,mul v8 v143,mul v5 v144,div v90 v0,mul v3 v35,mul v8 v145,add v8 v56,mul v8 v108,mul v1 v6,minus v109 v5,mul v8 v146,mul f v147,div v8 v148,mul v4 v81] (by decide +kernel)
def part3_24 : List ℕ := [2781,2784,2844,2856,2864,2868,2871,2872,2874,2876,2877,2878,2879,2881,2882,2883,2884,2886,2888,2889,2892,2896,2904,2915,2916,2955,2976,3024,3034,3072]
theorem up_part3_24 : Upper 3 part3_24 :=
  checked 3 part3_24 [div v56 v10,mul f v49,mul f v84,minus v109 v3,mul f v50,mul f v119,minus v109 v1,mul f v71,minus v109 v4,minus v109 f,minus v109 v2,minus v109 v0,minus v109 v7,add v7 v109,add v0 v109,add v2 v109,add f v109,add v4 v109,mul f v113,add v1 v109,mul f v120,mul f v51,add v3 v109,mul v5 v117,mul rep v137,mul v2 v78,mul f v52,div v11 v36,div v14 pair,mul v4 v58] (by decide +kernel)
def part3_25 : List ℕ := [3105,3145,3168,3180,3200,3240,3360,3375,3376,3445,3456,3600,3645,3708,3780,3831,3840,3888,3940,3975,4000,4032,4050,4055,4072,4087,4090,4092,4093,4094]
theorem up_part3_25 : Upper 3 part3_25 :=
  checked 3 part3_25 [add v8 v127,add v5 v109,mul v8 mixedF,div v149 v0,mul v8 mixed,div v110 dot,mul v10 v90,power 3 v150 v2,minus v151 v8,mul v5 v21,div v152 f,power 2 v20 v0,div v8 v153,mul v0 v56,div v93 f,minus v151 v5,mul v8 v154,mul v2 v110,mul f v78,mul v5 v150,mul v8 v155,mul v8 v122,div v8 v41,minus v156 v5,minus v151 v3,minus v151 v1,minus v151 v4,minus v151 f,minus v151 v2,minus v151 v0] (by decide +kernel)
def part3_26 : List ℕ := [4095,4097,4098,4099,4100,4102,4105,4120,4176,4240,4266,4284,4296,4302,4308,4311,4314,4316,4317,4318,4319,4321,4322,4323,4324,4326,4329,4332,4338,4344]
theorem up_part3_26 : Upper 3 part3_26 :=
  checked 3 part3_26 [minus v151 v7,add v7 v151,add v0 v151,add v2 v151,add f v151,add v4 v151,add v1 v151,add v3 v151,mul v4 v49,mul f v70,mul v4 v84,mul v4 v118,mul v4 v50,mul v4 v119,mul v4 v71,minus v156 v1,mul v4 v157,minus v156 f,minus v156 v2,minus v156 v0,minus v156 v7,add v7 v156,add v0 v156,add v2 v156,add f v156,mul v4 v136,add v1 v156,mul v4 v113,mul v4 v120,mul v4 v51] (by decide +kernel)
def part3_27 : List ℕ := [4356,4361,4374,4464,4480,4500,4505,4536,4585,4608,4635,4640,4770,4775,4800,4816,4860,4913,5016,5031,5034,5036,5037,5038,5039,5041,5042,5043,5044,5046]
theorem up_part3_27 : Upper 3 part3_27 :=
  checked 3 part3_27 [mul v4 v121,add v5 v151,mul v10 v137,mul v4 v52,div v128 v1,div v8 v45,mul v5 v80,div v1 v123,add v5 v156,mul v1 v58,div v56 dot,mul v8 v158,mul v5 v48,minus v90 v5,mul v8 v159,add v8 v151,mul v2 v79,power 3 v80 v2,minus v90 v3,minus v90 v1,minus v90 v4,minus v90 f,minus v90 v2,minus v90 v0,minus v90 v7,add v7 v90,add v0 v90,add v2 v90,add f v90,add v4 v90] (by decide +kernel)
def part3_28 : List ℕ := [5049,5064,5184,5300,5305,5400,5412,5562,5563,5565,5640,5670,5760,5784,5830,5832,5841,5910,6000,6048,6068,6095,6144,6160,6192,6215,6216,6254,6264,6288]
theorem up_part3_28 : Upper 3 part3_28 :=
  checked 3 part3_28 [add v1 v90,add v3 v90,mul v1 v89,mul v5 v19,add v5 v90,mul v2 v82,div v14 v60,mul v2 v56,add v10 v160,mul v5 v53,minus v149 v8,div v11 v28,mul v8 v13,mul v3 v63,mul v5 v55,power 3 v48 v2,minus v137 v8,mul v4 v78,mul v8 v30,div v76 v3,div v14 v55,mul v5 v43,mul v3 v37,mul v8 v161,mul v8 v138,minus v162 v5,mul v3 v124,mul v5 v24,mul v3 v87,mul v3 v38] (by decide +kernel)
def part3_29 : List ℕ := [6296,6312,6336,6344,6351,6354,6356,6357,6358,6359,6361,6362,6363,6364,6366,6369,6376,6384,6399,6400,6408,6426,6432,6444,6453,6456,6462,6466,6471,6474]
theorem up_part3_29 : Upper 3 part3_29 :=
  checked 3 part3_29 [minus v137 v5,mul v3 v101,minus v149 v3,mul v3 v139,minus v149 v1,minus v149 v4,minus v149 f,minus v149 v2,minus v149 v0,minus v149 v7,add v7 v149,add v0 v149,add v2 v149,add f v149,add v4 v149,add v1 v149,mul v3 v140,add v3 v149,mul v1 v84,power 2 v32 v0,mul v3 v112,mul v1 v118,mul v3 v40,mul v1 v50,mul v1 v119,mul v3 v65,mul v1 v71,mul v5 v25,minus v162 v1,mul v1 v163] (by decide +kernel)
def part3_30 : List ℕ := [6476,6477,6478,6479,6481,6482,6483,6484,6486,6489,6498,6504,6507,6516,6534,6537,6552,6555,6557,6558,6559,6560,6562,6563,6564,6565,6567,6570,6576,6585]
theorem up_part3_30 : Upper 3 part3_30 :=
  checked 3 part3_30 [minus v162 f,minus v162 v2,minus v162 v0,minus v162 v7,add v7 v162,add v0 v162,add v2 v162,add f v162,mul v1 v164,add v1 v162,mul v1 v113,add v3 v162,mul v1 v120,mul v1 v51,mul v1 v121,minus v137 v3,minus v137 v1,minus v137 v4,minus v137 f,minus v137 v2,minus v137 v0,minus v137 v7,add v7 v137,add v0 v137,add v2 v137,add f v137,add v4 v137,add v1 v137,mul v3 v42,add v3 v137] (by decide +kernel)
def part3_31 : List ℕ := [6625,6696,6720,6745,6768,6800,6826,6890,6912,6936,6960,7080,7155,7200,7281,7416,7420,7560,7680,7776,7920,7950,8000,8192,8640,8745,8748,8865,9216,9261]
theorem up_part3_31 : Upper 3 part3_31 :=
  checked 3 part3_31 [mul v5 v165,mul v1 v52,div v61 v3,add v5 v162,mul v8 v144,mul v8 v166,add v5 v137,mul v5 v27,div v152 v0,mul v3 v6,mul v8 v167,add v8 v149,mul v2 v127,mul f v82,add v8 v137,mul f v56,mul v5 v26,div v11 v18,mul v3 v68,power 5 v4 v9,mul v8 v117,mul v5 v168,power 3 v19 v2,power 13 v0 v21,div v135 v0,mul v5 v16,mul rep v169,mul v1 v78,power 2 v33 v0,power 3 v53 v2] (by decide +kernel)
def part3_32 : List ℕ := [9360,9540,9720,10000,10080,10240,10648,10800,10920,11124,11236,11250,11340,11520,11656,11660,11664,12096,12136,12144,12167,12240,12288,12536,12600,12720,12960,13104,13122,13440]
theorem up_part3_32 : Upper 3 part3_32 :=
  checked 3 part3_32 [mul v8 v21,mul f v127,mul v1 v104,power 4 v15 f,div v128 f,div v151 dot,power 3 v55 v2,mul v8 v150,mul v3 v81,mul v4 v56,power 2 v35 v0,div v8 v75,div v90 rep,mul f v109,minus v76 v14,mul v5 pair,mul v1 v110,div v11 v168,div v14 v117,div v96 v170,power 3 v43 v2,mul v8 v80,mul v3 v58,minus v14 v171,div v90 dot,mul v5 v18,div v11 v26,minus v152 v8,mul v0 v137,div v128 v2] (by decide +kernel)
def part3_33 : List ℕ := [13559,13800,13815,13818,13820,13821,13822,13823,13825,13826,13827,13828,13830,13833,13848,14089,14113,14310,14400,14544,14568,14580,14641,14809,14824,14827,14829,14830,14831,14832]
theorem up_part3_33 : Upper 3 part3_33 :=
  checked 3 part3_33 [minus v152 v5,minus v152 v3,minus v152 v1,minus v152 v4,minus v152 f,minus v152 v2,minus v152 v0,minus v152 v7,add v7 v152,add v0 v152,add v2 v152,add f v152,add v4 v152,add v1 v152,add v3 v152,add v5 v152,minus v172 v8,mul v3 v173,power 2 v36 v0,add v8 v152,minus v172 v5,mul v1 v79,power 4 v117 f,minus v172 v3,minus v172 v1,minus v172 v4,minus v172 f,minus v172 v2,minus v172 v0,minus v172 v7] (by decide +kernel)
def part3_34 : List ℕ := [14834,14835,14836,14837,14839,14842,14855,14857,15090,15096,15098,15111,15114,15116,15117,15118,15119,15121,15122,15123,15124,15126,15129,15144,15150,15385,15552,15553,15625,15840]
theorem up_part3_34 : Upper 3 part3_34 :=
  checked 3 part3_34 [add v7 v172,add v0 v172,add v2 v172,add f v172,add v4 v172,add v1 v172,minus v93 v5,add v3 v172,div v174 v3,minus v93 v3,add v5 v172,minus v93 v1,minus v93 v4,minus v93 f,minus v93 v2,minus v93 v0,div v175 v3,div v176 v3,add v0 v93,add v2 v93,add f v93,add v4 v93,add v1 v93,add v3 v93,div v177 v3,add v5 v93,div v11 v59,add v8 v172,power 6 v9 v4,mul v8 v55] (by decide +kernel)
def part3_35 : List ℕ := [15900,16128,16200,16384,16560,16686,16687,16704,16800,16960,16992,17015,17064,17136,17160,17184,17208,17232,17256,17264,17271,17274,17276,17277,17278,17279,17281,17282,17283,17284]
theorem up_part3_35 : Upper 3 part3_35 :=
  checked 3 part3_35 [mul v3 v147,mul dot v128,mul v1 v82,power 7 f v12,mul v8 v43,mul v1 v56,div v14 v13,mul v3 v49,mul v8 v59,mul v8 v178,mul v8 v24,minus v135 v5,mul v3 v84,mul v3 v118,div v179 v11,mul v3 v50,mul v3 v119,mul v3 v71,minus v135 v3,mul v3 v163,minus v135 v1,minus v135 v4,minus v135 f,minus v135 v2,minus v135 v0,minus v135 v7,add v7 v135,add v0 v135,add v2 v135,add f v135] (by decide +kernel)
def part3_36 : List ℕ := [17286,17289,17296,17304,17328,17352,17376,17424,17496,17545,17550,17568,17576,17600,17760,17856,17920,18000,18144,18720,18963,19080,19418,19440,19659,19674,19677,19679,19680,19681]
theorem up_part3_36 : Upper 3 part3_36 :=
  checked 3 part3_36 [add v4 v135,add v1 v135,mul v3 v164,add v3 v135,mul v3 v113,mul v3 v120,mul v3 v51,mul v3 v121,mul v3 v99,add v5 v135,div v181 v96,mul v8 v25,power 3 v27 v2,mul v8 v22,mul v8 v60,mul v3 v52,mul rep v128,mul v8 v165,div v11 v19,mul v8 v27,minus v169 v8,mul v2 v149,minus v169 v5,mul v2 v162,minus v169 v3,minus v169 v1,minus v169 v4,minus v169 f,minus v169 v2,minus v169 v0] (by decide +kernel)
def part3_37 : List ℕ := [19682,19684,19685,19686,19687,19689,19692,19707,19948,20160,20403,20736,21200,21465,21600,21952,22249,22250,22680,23328,23640,23760,24192,24576,25440,25920,26244,26880,27000,27648]
theorem up_part3_37 : Upper 3 part3_37 :=
  checked 3 part3_37 [minus v169 v7,add v7 v169,add v0 v169,add v2 v169,add f v169,add v4 v169,add v1 v169,add v3 v169,add v5 v169,div v128 v0,add v8 v169,power 4 v66 f,div v182 v1,mul v1 v127,div v183 v3,power 3 v26 v2,div v184 v4,div v185 v4,div v186 f,div v187 v0,mul v3 v78,mul v8 v16,div v11 v150,mul v4 v151,mul f v149,mul f v162,mul f v137,mul v10 v128,power 3 v168 v2,mul v0 v152] (by decide +kernel)
def part3_38 : List ℕ := [27784,28090,28125,28561,29140,29666,30240,30340,31104,31680,31800,32400,32654,32768,33109,33194,33350,33365,33368,33370,33371,33372,33373,33375,33376,33377,33378,33380,33383,33398]
theorem up_part3_38 : Upper 3 part3_38 :=
  checked 3 part3_38 [minus v61 v14,mul dot v188,div v8 v189,power 4 v21 f,minus v11 v190,mul v0 v172,div v0 v191,div v14 mixedF,minus v11 v192,mul v8 pair,mul v5 v36,power 2 v46 v0,minus v193 v8,power 15 v0 v150,minus v193 v5,div v194 f,minus v193 v3,minus v193 v1,div v195 f,minus v193 f,minus v193 v2,minus v193 v0,div v196 f,div v185 f,add v0 v193,add v2 v193,add f v193,div v197 f,add v1 v193,add v3 v193] (by decide +kernel)
def part3_39 : List ℕ := [33554,33639,34020,34094,34560,35937,36288,36408,36864,37608,37800,38160,38880,39366,39600,40055,40240,40296,40311,40314,40316,40317,40318,40319,40321,40322,40323,40324,40326,40329]
theorem up_part3_39 : Upper 3 part3_39 :=
  checked 3 part3_39 [div v198 f,add v5 v193,div v115 v3,add v8 v193,div v152 dot,power 3 v16 v2,div v76 f,div v14 v146,div v192 v1,minus v199 v11,div v200 v3,mul v4 v149,mul v3 v79,mul v4 v137,minus v128 v8,minus v128 v5,div v174 v1,minus v128 v3,minus v128 v1,minus v128 v4,minus v128 f,minus v128 v2,minus v128 v0,minus v128 v7,add v7 v128,add v0 v128,add v2 v128,add f v128,add v4 v128,add v1 v128] (by decide +kernel)
def part3_40 : List ℕ := [40344,40400,40585,41040,41472,42776,43200,44496,44498,44499,44500,44587,45360,45936,46080,46391,46632,46647,46650,46652,46653,46654,46655,46657,46658,46659,46660,46662,46665,46680]
theorem up_part3_40 : Upper 3 part3_40 :=
  checked 3 part3_40 [add v3 v128,div v177 v1,add v5 v128,add v8 v128,mul v2 v152,minus v14 v186,mul v3 v82,mul v3 v56,div v184 v2,mul v2 v172,div v185 v2,div v201 v2,div v11 v13,minus v187 v8,mul v8 v28,minus v187 v5,minus v187 v3,minus v187 v1,minus v187 v4,minus v187 f,minus v187 v2,minus v187 v0,minus v187 v7,add v7 v187,add v0 v187,add v2 v187,add f v187,add v4 v187,add v1 v187,add v3 v187] (by decide +kernel)
def part3_41 : List ℕ := [46921,47376,47700,47944,48384,50061,50625,51840,53396,53398,53400,53402,53408,53760,54432,54612,55296,55440,56700,57240,57304,57346,57600,58081,58320,59049,59332,59760,60215,60360]
theorem up_part3_41 : Upper 3 part3_41 :=
  checked 3 part3_41 [add v5 v187,add v8 v187,div v182 f,minus v202 v14,div v76 v2,div v1 v203,power 4 v150 f,div v11 v12,mul dot v204,minus v205 dot,mul dot v185,mul dot v206,mul dot v197,div v61 v2,div v11 v159,div v14 v130,mul f v152,div v207 v8,div v11 v129,mul v1 v149,minus v182 v14,div v208 f,div v183 v1,power 2 v63 v0,mul v1 v162,power 5 v1 v9,mul f v172,minus v209 v8,minus v209 v5,div v174 v4] (by decide +kernel)
def part3_42 : List ℕ := [60456,60471,60474,60476,60477,60478,60479,60481,60482,60483,60484,60486,60489,60504,60600,60745,61200,62514,63271,63600,63865,64512,64800,65536,66028,66388,66483,66724,66736,66739]
theorem up_part3_42 : Upper 3 part3_42 :=
  checked 3 part3_42 [minus v209 v3,minus v209 v1,minus v209 v4,minus v209 f,minus v209 v2,minus v209 v0,minus v209 v7,add v7 v209,add v0 v209,add v2 v209,add f v209,add v4 v209,add v1 v209,add v3 v209,div v177 v4,add v5 v209,add v8 v209,minus v11 v210,minus v14 v188,div v182 v2,mul v5 v63,mul v11 v41,div v11 v122,power 8 f v13,minus v211 v8,div v194 v0,minus v211 v5,minus v211 v3,div v195 v0,minus v211 v1] (by decide +kernel)
def part3_43 : List ℕ := [66742,66744,66745,66746,66747,66749,66750,66751,66752,66754,66757,66760,66772,67013,67081,67108,67468,67840,68040,68121,68635,68644,69120,69165,69169,69430,69505,69695,69696,69960]
theorem up_part3_43 : Upper 3 part3_43 :=
  checked 3 part3_43 [minus v211 v4,minus v211 f,minus v211 v2,div v196 v0,div v184 v0,div v212 v0,div v185 v0,add v2 v211,add f v211,add v4 v211,add v1 v211,div v197 v0,add v3 v211,add v5 v211,power 2 v124 v0,div v198 v0,add v8 v211,mul v5 v37,div v11 v154,power 2 v87 v0,mul v5 v124,power 2 v38 v0,mul f v135,mul v5 v87,power 2 v101 v0,mul v5 v38,minus v188 v8,mul v5 v101,power 2 v91 v0,minus v188 v5] (by decide +kernel)
def part3_44 : List ℕ := [69984,70119,70201,70216,70219,70221,70222,70223,70224,70226,70227,70228,70229,70231,70234,70249,70331,70490,70755,70756,70945,71020,71022,71285,71289,71680,71815,71824,72361,72576]
theorem up_part3_44 : Upper 3 part3_44 :=
  checked 3 part3_44 [div v187 v10,mul v5 v213,minus v188 v3,minus v188 v1,minus v188 v4,minus v188 f,minus v188 v2,minus v188 v0,minus v188 v7,add v7 v188,add v0 v188,add v2 v188,add f v188,add v4 v188,add v1 v188,add v3 v188,mul v5 v214,add v5 v188,mul v5 v112,power 2 v39 v0,add v8 v188,mul v5 v40,div v215 v216,mul v5 v65,power 2 v112 v0,mul v11 v153,mul v5 v88,power 2 v40 v0,power 2 v65 v0,div v11 v9] (by decide +kernel)
def part3_45 : List ℕ := [72610,73016,73441,75076,76320,76585,77760,78732,80640,81648,82944,83435,83521,84800,85184,86400,86840,88996,88998,89000,89174,90000,90455,90540,90696,90711,90714,90716,90717,90718]
theorem up_part3_45 : Upper 3 part3_45 :=
  checked 3 part3_45 [mul v5 v42,minus v14 v209,power 2 v88 v0,power 2 v42 v0,mul v8 v35,mul v5 v6,div v11 v217,mul f v169,mul v0 v128,div v11 mixed,div v192 f,div v190 f,power 2 v6 v0,mul v8 v218,power 3 pair v2,mul v8 v36,minus v14 v187,mul v10 v184,mul v4 v172,mul v10 v185,mul v10 v201,minus v186 v8,minus v186 v5,div v174 f,minus v186 v3,minus v186 v1,div v175 f,minus v186 f,minus v186 v2,minus v186 v0] (by decide +kernel)
def part3_46 : List ℕ := [90719,90721,90722,90723,90724,90726,90729,90744,90900,90985,91440,93176,93312,95400,95888,96768,98304,100122,100736,100800,102060,102400,103680,104976,107520,108424,108864,110592,113813,114692]
theorem up_part3_46 : Upper 3 part3_46 :=
  checked 3 part3_46 [div v219 f,div v220 f,add v0 v186,add v2 v186,add f v186,div v176 f,add v1 v186,add v3 v186,div v177 f,add v5 v186,add v8 v186,minus v14 v128,mul v0 v187,div v182 v0,minus v11 v221,mul v11 v148,mul v3 v151,minus v14 v193,minus v11 v222,div v128 dot,div v11 v145,power 2 v68 v0,mul v4 v135,power 4 v48 f,mul v11 v142,minus v223 v14,div v11 v141,div v192 v2,minus v14 v169,div v208 v0] (by decide +kernel)
def part3_47 : List ℕ := [116216,116640,117649,118098,118376,118663,119672,120240,120575,120695,120720,120936,120951,120952,120954,120956,120957,120958,120959,120961,120962,120963,120964,120966,120968,120969,120984,121200,121225,121680]
theorem up_part3_47 : Upper 3 part3_47 :=
  checked 3 part3_47 [minus v14 v135,div v187 dot,power 6 v12 v4,mul v4 v169,minus v14 v93,minus v14 v172,minus v14 v152,minus v171 v8,mul v5 v81,minus v171 v5,div v174 v2,minus v171 v3,minus v171 v1,div v175 v2,minus v171 v4,minus v171 f,div v224 v2,minus v171 v0,minus v171 v7,add v7 v171,add v0 v171,div v225 v2,add f v171,add v4 v171,div v176 v2,add v1 v171,add v3 v171,div v177 v2,add v5 v171,add v8 v171] (by decide +kernel)
def part3_48 : List ℕ := [124094,124416,126935,127016,127136,127200,128456,128648,129176,129400,129600,130616,131072,131111,131336,131642,131696,131876,131906,132056,132200,132416,132436,132511,132701,132752,132767,132770,132772,132773]
theorem up_part3_48 : Upper 3 part3_48 :=
  checked 3 part3_48 [div v226 f,mul v1 v152,minus v14 v137,minus v14 v162,minus v14 v149,mul v8 v227,minus v14 v90,minus v222 v14,minus v14 v156,minus v14 v151,div v183 f,minus v14 v109,div v222 v0,minus v14 v127,minus v14 v134,minus v14 v56,minus v14 v82,minus v14 v79,minus v14 v105,minus v14 v116,minus v14 v110,minus v14 v104,minus v14 v70,minus v72 v8,minus v14 v100,minus v194 v3,minus v14 v99,minus v194 v4,minus v194 f,minus v194 v2] (by decide +kernel)
def part3_49 : List ℕ := [132774,132775,132777,132778,132779,132780,132782,132785,132800,132920,132966,132984,132992,133016,133041,133136,133176,133207,133208,133222,133225,133227,133228,133229,133230,133232,133233,133234,133235,133237]
theorem up_part3_49 : Upper 3 part3_49 :=
  checked 3 part3_49 [minus v194 v0,minus v194 v7,add v7 v194,add v0 v194,add v2 v194,add f v194,add v4 v194,add v1 v194,add v3 v194,minus v14 v89,minus v14 v54,minus v14 v58,minus v14 v86,minus v14 v83,minus v201 v8,minus v14 v69,minus v14 v68,minus v72 v3,minus v14 v67,minus v72 v1,v73,minus v72 f,minus v72 v2,minus v72 v0,minus v72 v7,add v7 v72,add v0 v72,add v2 v72,add f v72,add v4 v72] (by decide +kernel)
def part3_50 : List ℕ := [133240,133255,133256,133280,133316,133352,133376,133390,133400,133415,133416,133424,133432,133436,133442,133448,133452,133460,133463,133466,133468,133469,133470,133471,133473,133474,133475,133476,133478,133479]
theorem up_part3_50 : Upper 3 part3_50 :=
  checked 3 part3_50 [minus v14 v37,add v3 v72,minus v14 v62,minus v14 v57,minus v14 v46,minus v14 v44,minus v14 v36,minus v14 v35,minus v14 v33,minus v14 v31,minus v14 v32,minus v14 v29,minus v14 v28,minus v14 v20,minus v14 v23,minus v195 v3,minus v14 pair,minus v14 v17,minus v195 v1,minus v195 v4,minus v195 f,minus v195 v2,minus v195 v0,minus v195 v7,add v7 v195,add v0 v195,add v2 v195,add f v195,minus v228 v1,minus v14 v80] (by decide +kernel)
def part3_51 : List ℕ := [133480,133481,133483,133484,133485,133486,133488,133489,133491,133501,133503,133504,133506,133507,133508,133509,133511,133512,133513,133514,133516,133517,133518,133519,133521,133522,133523,133524,133526,133529]
theorem up_part3_51 : Upper 3 part3_51 :=
  checked 3 part3_51 [minus v14 v64,add v1 v195,minus v228 f,minus v14 v66,minus v228 v0,minus v14 v15,minus v196 f,add v0 v228,add f v228,minus v206 f,minus v206 v0,add f v185,add v14 v15,add v0 v206,add v14 v66,add f v206,minus v197 v1,add v14 v64,add v14 v80,add v1 v206,minus v197 f,minus v197 v2,minus v197 v0,minus v197 v7,add v7 v197,add v0 v197,add v2 v197,add f v197,add v4 v197,add v1 v197] (by decide +kernel)
def part3_52 : List ℕ := [133532,133540,133544,133550,133556,133560,133568,133576,133577,133592,133602,133616,133640,133676,133712,133736,133737,133752,133755,133757,133758,133759,133760,133762,133763,133764,133765,133767,133770,133784]
theorem up_part3_52 : Upper 3 part3_52 :=
  checked 3 part3_52 [add v14 v17,add v14 pair,add v3 v197,add v14 v23,add v14 v20,add v14 v28,add v14 v29,add v14 v32,add v14 v31,add v14 v33,add v14 v35,add v14 v36,add v14 v44,add v14 v46,add v14 v57,add v14 v62,minus v201 v3,add v14 v37,minus v201 v4,minus v201 f,minus v201 v2,minus v201 v0,minus v201 v7,add v7 v201,add v0 v201,add v2 v201,add f v201,add v4 v201,add v1 v201,add v14 v67] (by decide +kernel)
def part3_53 : List ℕ := [133785,133816,133856,133951,133976,134000,134008,134026,134072,134192,134207,134210,134212,134213,134214,134215,134217,134218,134219,134220,134222,134225,134240,134291,134481,134556,134576,134792,134936,135086]
theorem up_part3_53 : Upper 3 part3_53 :=
  checked 3 part3_53 [add v3 v201,add v14 v68,add v14 v69,add v8 v72,add v14 v83,add v14 v86,add v14 v58,add v14 v54,add v14 v89,minus v198 v3,minus v198 v1,minus v198 v4,minus v198 f,minus v198 v2,minus v198 v0,minus v198 v7,add v7 v198,add v0 v198,add v2 v198,add f v198,add v4 v198,add v14 v99,add v3 v198,add v14 v100,add v8 v201,add v14 v70,add v14 v104,add v14 v110,add v14 v116,add v14 v105] (by decide +kernel)
def part3_54 : List ℕ := [135116,135296,135350,135656,135680,135881,136080,136376,137592,137816,138536,139856,139968,139976,140057,140450,144432,144864,144887,145046,145128,145143,145146,145148,145149,145150,145151,145153,145154,145155]
theorem up_part3_54 : Upper 3 part3_54 :=
  checked 3 part3_54 [add v14 v79,add v14 v82,add v14 v56,add v14 v134,mul v5 v58,add v14 v127,div v1 v191,add v14 v109,add v14 v151,add v14 v156,add v14 v90,add v14 v149,mul v2 v187,add v14 v162,add v14 v137,mul v0 v188,minus v76 v8,mul dot v174,minus v76 v5,mul dot v229,minus v76 v3,minus v76 v1,minus v76 v4,minus v76 f,minus v76 v2,minus v76 v0,minus v76 v7,add v7 v76,add v0 v76,add v2 v76] (by decide +kernel)
def part3_55 : List ℕ := [145156,145158,145161,145176,145258,145417,145440,145872,147320,147456,148329,148616,150183,150776,151200,152640,153179,155520,157464,160000,160560,160960,161015,161256,161271,161274,161276,161277,161278,161279]
theorem up_part3_55 : Upper 3 part3_55 :=
  checked 3 part3_55 [add f v76,add v4 v76,v77,add v3 v76,mul dot v230,add v5 v76,mul dot v177,add v8 v76,add v14 v152,mul rep v192,div v231 v1,add v14 v93,div v14 v103,add v14 v135,div v232 v3,mul v3 v149,add v14 v169,mul v1 v135,mul v3 v137,power 4 v19 f,minus v61 v8,mul rep v174,minus v61 v5,minus v61 v3,minus v61 v1,minus v61 v4,minus v61 f,minus v61 v2,minus v61 v0,minus v61 v7] (by decide +kernel)
def part3_56 : List ℕ := [161281,161282,161283,161284,161286,161289,161304,161545,161600,162000,162636,165888,166870,168561,171104,172080,172800,173520,173816,177147,180152,180720,181080,181175,181416,181428,181431,181434,181436,181437]
theorem up_part3_56 : Upper 3 part3_56 :=
  checked 3 part3_56 [add v7 v61,add v0 v61,add v2 v61,add f v61,add v4 v61,add v1 v61,add v3 v61,add v5 v61,mul rep v177,add v8 v61,minus v11 v233,div v192 v0,div v14 v106,minus v234 v11,minus v235 v11,minus v11 v182,div v183 v2,mul v8 v63,add v14 v128,mul v1 v169,add v14 v187,minus v202 v8,div v174 v0,minus v202 v5,minus v202 v3,div v175 v0,minus v202 v1,minus v202 v4,minus v202 f,minus v202 v2] (by decide +kernel)
def part3_57 : List ℕ := [181438,181439,181441,181442,181443,181444,181446,181449,181452,181464,181705,181800,182160,184320,184440,186480,186624,187920,188415,188640,189210,189360,189740,190005,190080,190270,190320,190480,190512,190535]
theorem up_part3_57 : Upper 3 part3_57 :=
  checked 3 part3_57 [div v219 v0,div v236 v0,div v237 v0,div v220 v0,add v2 v202,add f v202,add v4 v202,add v1 v202,div v176 v0,add v3 v202,add v5 v202,div v177 v0,add v8 v202,mul v8 v37,mul v5 v49,mul v8 v124,mul f v187,mul v8 v87,mul v5 v84,mul v8 v38,mul v5 v118,mul v8 v101,mul v5 v50,mul v5 v119,mul v8 v91,mul v5 v71,mul v8 v139,mul v8 v238,mul v8 v213,mul v5 v157] (by decide +kernel)
def part3_58 : List ℕ := [190694,190776,190791,190794,190796,190797,190798,190799,190801,190802,190803,190804,190806,190809,190824,190906,191065,191088,191120,191280,191330,191520,191595,191860,192240,192390,192960,193185,193680,193976]
theorem up_part3_58 : Upper 3 part3_58 :=
  checked 3 part3_58 [mul v5 v131,minus v182 v3,minus v182 v1,minus v182 v4,minus v182 f,minus v182 v2,minus v182 v0,minus v182 v7,add v7 v182,add v0 v182,add v2 v182,add f v182,add v4 v182,add v1 v182,add v3 v182,mul v5 v132,mul v5 v136,mul v8 v214,mul v8 v239,mul v8 v140,mul v5 v113,mul v8 v39,mul v5 v120,mul v5 v51,mul v8 v112,mul v5 v121,mul v8 v40,mul v5 v99,mul v8 v65,add v14 v209] (by decide +kernel)
def part3_59 : List ℕ := [194481,195120,197160,197280,198280,199164,199524,199979,200208,200220,200235,200238,200240,200241,200242,200243,200245,200246,200247,200248,200250,200253,200268,200280,200509,200964,201324,201600,203721,204120]
theorem up_part3_59 : Upper 3 part3_59 :=
  checked 3 part3_59 [power 4 v53 f,mul v8 v88,mul v5 v52,mul v8 v42,minus v192 v14,div v194 v10,minus v233 v8,minus v233 v5,div v195 v10,minus v233 v3,minus v233 v1,div v196 v10,minus v233 f,div v184 v10,minus v233 v0,minus v233 v7,add v7 v233,add v0 v233,div v212 v10,add f v233,div v185 v10,add v1 v233,add v3 v233,div v197 v10,add v5 v233,add v8 v233,div v198 v10,minus v11 v61,add v14 v188,div v115 f] (by decide +kernel)
def part3_60 : List ℕ := [207025,207360,208080,210675,216000,217728,221184,224216,226800,228664,229119,229360,229375,229378,229380,229381,229382,229383,229385,229386,229387,229388,229390,229393,229408,229649,230104,230400,233280,234256]
theorem up_part3_60 : Upper 3 part3_60 :=
  checked 3 part3_60 [power 2 v81 v0,mul dot v183,mul v8 v6,mul v2 v188,power 3 v20 v2,minus v11 v76,mul v10 v192,add v14 v186,div v200 f,minus v208 v8,minus v208 v5,minus v208 v3,minus v208 v1,minus v208 v4,minus v208 f,minus v208 v2,minus v208 v0,minus v208 v7,add v7 v208,add v0 v208,add v2 v208,add f v208,add v4 v208,add v1 v208,add v3 v208,add v5 v208,add v8 v208,mul rep v183,div v11 v114,power 4 v55 f] (by decide +kernel)
def part3_61 : List ℕ := [236196,241200,241440,241655,241896,241904,241911,241914,241916,241917,241918,241919,241921,241922,241923,241924,241926,241929,241936,241944,242185,242400,242640,248188,254016,254456,255024,259200,261025,261424]
theorem up_part3_61 : Upper 3 part3_61 :=
  checked 3 part3_61 [mul rep v234,minus v223 v8,mul v10 v174,minus v223 v5,minus v223 v3,mul v10 v175,minus v223 v1,mul v10 v224,minus v223 f,minus v223 v2,minus v223 v0,minus v223 v7,add v7 v223,add v0 v223,add v2 v223,add f v223,mul v10 v225,add v1 v223,mul v10 v176,add v3 v223,add v5 v223,mul v10 v177,add v8 v223,div v226 v0,power 2 v86 v0,add v14 v171,div v96 v240,div v11 v74,mul v5 v78,minus v222 v8] (by decide +kernel)
def part3_62 : List ℕ := [261879,262120,262135,262138,262140,262141,262142,262143,262145,262146,262147,262148,262150,262153,262168,262409,262864,265552,266272,266462,266727,266944,266968,266974,266980,266983,266984,266986,266988,266989]
theorem up_part3_62 : Upper 3 part3_62 :=
  checked 3 part3_62 [minus v222 v5,minus v222 v3,minus v222 v1,minus v222 v4,minus v222 f,minus v222 v2,minus v222 v0,minus v222 v7,add v7 v222,add v0 v222,add v2 v222,add f v222,add v4 v222,add v1 v222,add v3 v222,add v5 v222,add v8 v222,mul v0 v194,minus v221 v8,mul v0 v72,minus v221 v5,mul v0 v195,minus v221 v3,mul v0 v228,mul v0 v204,minus v221 v1,mul v0 v196,mul v0 v241,minus v221 f,minus v221 v2] (by decide +kernel)
def part3_63 : List ℕ := [266990,266991,266993,266994,266995,266996,266998,267000,267001,267004,267010,267016,267040,267257,267522,267712,268432,272160,278648,279841,279936,280900,286200,290304,292655,294776,296132,298746,299646,300101]
theorem up_part3_63 : Upper 3 part3_63 :=
  checked 3 part3_63 [minus v221 v0,minus v221 v7,add v7 v221,add v0 v221,add v2 v221,add f v221,mul v0 v242,mul v0 v185,add v1 v221,mul v0 v243,mul v0 v206,add v3 v221,mul v0 v197,add v5 v221,mul v0 v201,add v8 v221,mul v0 v198,minus v11 v186,add v14 v76,power 4 v43 f,power 7 v4 v12,mul f v188,mul v8 v244,mul v11 v106,minus v11 v188,add v14 v61,minus v11 v211,div v194 rep,minus v210 v8,minus v210 v5] (by decide +kernel)
def part3_64 : List ℕ := [300312,300342,300357,300360,300362,300363,300364,300365,300367,300368,300369,300370,300372,300375,300390,300420,300631,301086,301986,302400,303400,306432,314936,316224,322560,324296,326592,327600,329506,331056]
theorem up_part3_64 : Upper 3 part3_64 :=
  checked 3 part3_64 [div v195 rep,minus v210 v3,div v196 rep,minus v210 v4,minus v210 f,minus v210 v2,minus v210 v0,div v245 rep,div v246 rep,add v0 v210,add v2 v210,add f v210,add v4 v210,div v185 rep,add v3 v210,div v197 rep,add v5 v210,add v8 v210,div v198 rep,div v200 v2,div v14 double,mul v11 v92,add v14 v202,minus v11 v187,minus v11 v128,add v14 v182,mul v11 v102,mul v8 v81,minus v11 v193,minus v192 v8] (by decide +kernel)
def part3_65 : List ℕ := [331511,331752,331767,331770,331772,331773,331774,331775,331777,331778,331779,331780,331782,331785,331800,331940,332041,332496,333020,333475,333680,333716,333725,333730,333731,333734,333735,333736,333737,333738]
theorem up_part3_65 : Upper 3 part3_65 :=
  checked 3 part3_65 [minus v192 v5,minus v192 v3,minus v192 v1,minus v192 v4,minus v192 f,minus v192 v2,minus v192 v0,minus v192 v7,add v7 v192,add v0 v192,add v2 v192,add f v192,add v4 v192,add v1 v192,add v3 v192,div v194 dot,add v5 v192,add v8 v192,minus v190 v8,minus v190 v5,div v195 dot,minus v190 v3,div v204 dot,div v196 dot,minus v190 v1,minus v190 v4,div v184 dot,minus v190 f,minus v190 v2,minus v190 v0] (by decide +kernel)
def part3_66 : List ℕ := [333739,333741,333742,333743,333744,333745,333746,333749,333750,333755,333764,333800,334005,334460,335540,340200,343197,343440,344076,345600,347760,348047,349056,354294,355992,356319,356400,356520,357840,358560]
theorem up_part3_66 : Upper 3 part3_66 :=
  checked 3 part3_66 [div v247 dot,div v248 dot,add v0 v190,add v2 v190,add f v190,div v212 dot,add v4 v190,add v1 v190,div v185 dot,div v243 dot,add v3 v190,div v197 dot,add v5 v190,add v8 v190,div v198 dot,div v11 v97,minus v11 v169,mul v5 v110,div v208 v10,minus v11 v135,minus v11 v93,minus v11 v172,minus v11 v152,mul v10 v234,mul v3 v172,minus v11 v137,minus v11 v162,minus v11 v149,minus v11 v90,minus v11 v156] (by decide +kernel)
def part3_67 : List ℕ := [358784,360000,360495,360720,361026,361080,361260,361290,361440,361584,361800,361820,361895,362085,362136,362151,362154,362156,362157,362158,362159,362161,362162,362163,362164,362166,362169,362184,362304,362350]
theorem up_part3_67 : Upper 3 part3_67 :=
  checked 3 part3_67 [minus v11 v151,minus v11 v109,minus v11 v127,minus v11 v134,minus v11 v56,minus v11 v82,minus v11 v79,minus v11 v105,minus v11 v116,minus v11 v110,minus v11 v104,minus v11 v70,minus v229 v8,minus v11 v100,minus v174 v3,minus v11 v99,minus v174 v4,minus v174 f,minus v174 v2,minus v174 v0,minus v174 v7,add v7 v174,add v0 v174,add v2 v174,add f v174,add v4 v174,add v1 v174,add v3 v174,minus v11 v89,minus v11 v54] (by decide +kernel)
def part3_68 : List ℕ := [362368,362376,362400,362425,362520,362560,362591,362592,362606,362609,362611,362612,362613,362614,362616,362617,362618,362619,362621,362624,362639,362640,362664,362700,362736,362760,362774,362784,362799,362800]
theorem up_part3_68 : Upper 3 part3_68 :=
  checked 3 part3_68 [minus v11 v58,minus v11 v86,minus v11 v83,minus v230 v8,minus v11 v69,minus v11 v68,minus v229 v3,minus v11 v67,minus v229 v1,minus v229 v4,minus v229 f,minus v229 v2,minus v229 v0,minus v229 v7,add v7 v229,add v0 v229,add v2 v229,add f v229,add v4 v229,minus v11 v37,add v3 v229,minus v11 v62,minus v11 v57,minus v11 v46,minus v11 v44,minus v11 v36,minus v11 v35,minus v11 v33,minus v11 v31,minus v11 v32] (by decide +kernel)
def part3_69 : List ℕ := [362808,362816,362820,362826,362832,362836,362844,362847,362850,362852,362853,362854,362855,362857,362858,362859,362860,362862,362863,362864,362865,362867,362868,362869,362870,362872,362873,362875,362885,362887]
theorem up_part3_69 : Upper 3 part3_69 :=
  checked 3 part3_69 [minus v11 v29,minus v11 v28,minus v11 v20,minus v11 v23,minus v175 v3,minus v11 pair,minus v11 v17,minus v175 v1,minus v175 v4,minus v175 f,minus v175 v2,minus v175 v0,minus v175 v7,add v7 v175,add v0 v175,add v2 v175,add f v175,minus v224 v1,minus v11 v80,minus v11 v64,add v1 v175,minus v224 f,minus v11 v66,minus v224 v0,minus v11 v15,minus v219 f,add v0 v224,add f v224,minus v225 f,minus v225 v0] (by decide +kernel)
def part3_70 : List ℕ := [362888,362890,362891,362892,362893,362895,362896,362897,362898,362900,362901,362902,362903,362905,362906,362907,362908,362910,362913,362916,362924,362928,362934,362940,362944,362952,362960,362961,362976,362986]
theorem up_part3_70 : Upper 3 part3_70 :=
  checked 3 part3_70 [add f v220,add v11 v15,add v0 v225,add v11 v66,add f v225,minus v176 v1,add v11 v64,add v11 v80,add v1 v225,minus v176 f,minus v176 v2,minus v176 v0,minus v176 v7,add v7 v176,add v0 v176,add v2 v176,add f v176,add v4 v176,add v1 v176,add v11 v17,add v11 pair,add v3 v176,add v11 v23,add v11 v20,add v11 v28,add v11 v29,add v11 v32,add v11 v31,add v11 v33,add v11 v35] (by decide +kernel)
def part3_71 : List ℕ := [363000,363024,363060,363096,363120,363121,363136,363139,363141,363142,363143,363144,363146,363147,363148,363149,363151,363154,363168,363169,363200,363240,363335,363360,363384,363392,363410,363456,363576,363591]
theorem up_part3_71 : Upper 3 part3_71 :=
  checked 3 part3_71 [add v11 v36,add v11 v44,add v11 v46,add v11 v57,add v11 v62,minus v230 v3,add v11 v37,minus v230 v4,minus v230 f,minus v230 v2,minus v230 v0,minus v230 v7,add v7 v230,add v0 v230,add v2 v230,add f v230,add v4 v230,add v1 v230,add v11 v67,add v3 v230,add v11 v68,add v11 v69,add v8 v229,add v11 v83,add v11 v86,add v11 v58,add v11 v54,add v11 v89,minus v177 v3,minus v177 v1] (by decide +kernel)
def part3_72 : List ℕ := [363594,363596,363597,363598,363599,363601,363602,363603,363604,363606,363609,363624,363675,363865,363940,363960,364176,364320,364470,364500,364680,364734,365040,365265,365760,366976,367200,367920,368640,369240]
theorem up_part3_72 : Upper 3 part3_72 :=
  checked 3 part3_72 [minus v177 v4,minus v177 f,minus v177 v2,minus v177 v0,minus v177 v7,add v7 v177,add v0 v177,add v2 v177,add f v177,add v4 v177,add v11 v99,add v3 v177,add v11 v100,add v8 v230,add v11 v70,add v11 v104,add v11 v110,add v11 v116,add v11 v105,add v11 v79,add v11 v82,add v11 v56,add v11 v134,add v11 v127,add v11 v109,add v11 v151,add v11 v156,add v11 v90,mul v8 v58,add v11 v149] (by decide +kernel)
def part3_73 : List ℕ := [369360,369441,373248,375416,376704,377713,378000,380160,381600,382563,384904,387072,390625,393216,395640,396254,397945,398328,399693,399768,400223,400416,400461,400464,400470,400476,400479,400482,400484,400485]
theorem up_part3_73 : Upper 3 part3_73 :=
  checked 3 part3_73 [add v11 v162,add v11 v137,power 3 v29 v2,add v14 v223,add v11 v152,add v11 v172,add v11 v93,add v11 v135,mul v0 v182,add v11 v169,minus v183 v14,mul v11 v97,power 4 v165 f,div v222 v10,add v14 v222,add v11 v193,minus v234 v14,mul v2 v194,mul v2 v72,minus v199 v8,minus v199 v5,mul v2 v195,mul v2 v228,minus v199 v3,mul v2 v204,mul v2 v196,minus v199 v1,mul v2 v184,minus v199 f,minus v199 v2] (by decide +kernel)
def part3_74 : List ℕ := [400486,400487,400489,400490,400491,400492,400494,400497,400500,400506,400512,400515,400560,400753,401208,401283,402648,403200,408240,409536,410824,414720,419904,421350,423360,429300,429628,433105,433862,435456]
theorem up_part3_74 : Upper 3 part3_74 :=
  checked 3 part3_74 [minus v199 v0,minus v199 v7,add v7 v199,add v0 v199,mul v2 v249,add f v199,mul v2 v212,add v1 v199,mul v2 v185,mul v2 v243,add v3 v199,mul v2 v206,mul v2 v197,add v5 v199,add v8 v199,mul v2 v201,mul v2 v198,div v232 v1,div v11 v103,add v11 v187,minus v250 v14,mul v3 v135,div v251 v3,mul v4 v188,add v11 v209,mul v8 v173,add v11 v211,add v11 v188,add v14 v210,mul v2 v76] (by decide +kernel)
def part3_75 : List ℕ := [438096,444987,450549,453600,456976,458768,465272,467236,472392,477000,483840,484416,491310,491400,495656,496111,496352,496367,496370,496372,496373,496374,496375,496377,496378,496379,496380,496382,496385,496400]
theorem up_part3_75 : Upper 3 part3_75 :=
  checked 3 part3_75 [minus v252 v11,div v231 v2,div v14 v142,div v11 v106,power 4 v27 f,mul v0 v208,add v14 v192,add v14 v190,mul v3 v169,mul v8 v147,div v253 v2,power 2 v49 v0,mul v5 v56,div v254 v96,minus v226 v8,minus v226 v5,minus v226 v3,minus v226 v1,minus v226 v4,minus v226 f,minus v226 v2,minus v226 v0,minus v226 v7,add v7 v226,add v0 v226,add v2 v226,add f v226,add v4 v226,add v1 v226,add v3 v226] (by decide +kernel)
def part3_76 : List ℕ := [496641,497096,497664,500610,501120,505521,508032,509796,511920,512000,512656,514080,514089,515520,515524,516114,516240,516960,516961,517680,517920,518080,518112,518135,518376,518391,518394,518396,518397,518398]
theorem up_part3_76 : Upper 3 part3_76 :=
  checked 3 part3_76 [add v5 v226,add v8 v226,div v192 v10,div v14 v148,mul v8 v49,power 2 v84 v0,add v11 v76,power 2 v118 v0,mul v8 v84,power 3 v32 v2,power 2 v50 v0,mul v8 v118,power 2 v119 v0,mul v8 v50,power 2 v71 v0,div v208 rep,mul v8 v119,mul v8 v71,power 2 v157 v0,minus v183 v8,mul v8 v163,mul v8 v125,mul v8 v131,minus v183 v5,minus v183 v3,minus v183 v1,minus v183 v4,minus v183 f,minus v183 v2,minus v183 v0] (by decide +kernel)
def part3_77 : List ℕ := [518399,518401,518402,518403,518404,518406,518409,518424,518665,518688,518720,518880,519120,519840,519841,520560,520562,521280,521284,522720,522729,524160,524176,524288,524880,527076,530721,531104,531176,531417]
theorem up_part3_77 : Upper 3 part3_77 :=
  checked 3 part3_77 [minus v183 v7,add v7 v183,add v0 v183,add v2 v183,add f v183,add v4 v183,add v1 v183,add v3 v183,add v5 v183,mul v8 v132,mul v8 v126,mul v8 v164,add v8 v183,mul v8 v113,power 2 v136 v0,mul v8 v120,div v255 v256,mul v8 v51,power 2 v113 v0,mul v8 v121,power 2 v120 v0,add v11 v61,power 2 v51 v0,mul v0 v222,mul v8 v99,power 2 v121 v0,minus v234 v8,mul f v194,minus v234 v5,minus v234 v3] (by decide +kernel)
def part3_78 : List ℕ := [531432,531435,531437,531438,531439,531440,531442,531443,531444,531445,531447,531450,531465,531706,532161,532924,533264,533719,533888,533948,533960,533968,533972,533975,533976,533978,533980,533981,533982,533983]
theorem up_part3_78 : Upper 3 part3_78 :=
  checked 3 part3_78 [minus v234 v1,minus v234 v4,minus v234 f,minus v234 v2,minus v234 v0,minus v234 v7,add v7 v234,add v0 v234,add v2 v234,add f v234,add v4 v234,add v1 v234,add v3 v234,add v5 v234,add v8 v234,mul f v72,minus v235 v8,minus v235 v5,mul f v195,mul f v228,minus v235 v3,mul f v196,mul f v241,minus v235 v1,mul f v184,minus v235 v4,minus v235 f,minus v235 v2,minus v235 v0,minus v235 v7] (by decide +kernel)
def part3_79 : List ℕ := [533985,533986,533987,533988,533990,533992,533993,533996,534000,534008,534020,534080,534249,534704,535044,535680,536864,543240,543600,544055,544284,544296,544311,544314,544316,544317,544318,544319,544321,544322]
theorem up_part3_79 : Upper 3 part3_79 :=
  checked 3 part3_79 [add v7 v235,add v0 v235,add v2 v235,add f v235,add v4 v235,mul f v212,add v1 v235,mul f v242,mul f v185,add v3 v235,mul f v206,mul f v197,add v5 v235,add v8 v235,mul f v201,mul v8 v52,mul f v198,div v174 v10,minus v250 v8,minus v250 v5,div v175 v10,minus v250 v3,minus v250 v1,div v219 v10,minus v250 f,div v236 v10,minus v250 v0,minus v250 v7,add v7 v250,add v0 v250] (by decide +kernel)
def part3_80 : List ℕ := [544323,544324,544326,544329,544344,544356,544585,545040,545400,553536,553680,563124,564480,572400,573460,580608,589824,592264,593316,600732,604800,614656,625024,629872,632025,645120,651896,653184,655360,663246]
theorem up_part3_80 : Upper 3 part3_80 :=
  checked 3 part3_80 [div v237 v10,add f v250,div v220 v10,add v1 v250,add v3 v250,div v176 v10,add v5 v250,add v8 v250,div v177 v10,power 2 v52 v0,add v11 v182,add v11 v233,mul v11 v114,mul v2 v182,div v208 dot,mul f v76,div v222 rep,add v11 v208,mul rep v231,div v257 v0,div v232 v4,power 4 v26 f,add v11 v222,add v11 v221,mul v1 v188,mul f v61,add v14 v183,div v11 v85,div v222 dot,add v11 v210] (by decide +kernel)
def part3_81 : List ℕ := [663552,664937,665280,667480,677816,682984,688152,694656,696620,709200,724320,725040,725230,725495,725712,725736,725742,725748,725751,725752,725754,725756,725757,725758,725759,725761,725762,725763,725764,725766]
theorem up_part3_81 : Upper 3 part3_81 :=
  checked 3 part3_81 [mul v0 v192,add v14 v234,div v258 v8,mul v14 v9,add v14 v250,minus v115 v14,mul v2 v208,add v11 v192,add v11 v190,mul v8 v78,mul v0 v174,minus v259 v8,mul v0 v229,minus v259 v5,mul v0 v175,minus v259 v3,mul v0 v224,mul v0 v260,minus v259 v1,mul v0 v219,mul v0 v261,minus v259 f,minus v259 v2,minus v259 v0,minus v259 v7,add v7 v259,add v0 v259,add v2 v259,add f v259,mul v0 v262] (by decide +kernel)
def part3_82 : List ℕ := [725768,725769,725772,725778,725784,725808,726025,726290,726480,727200,744564,746496,750915,763200,763368,773704,777600,786432,796656,799386,800256,800711,800832,800922,800940,800952,800958,800964,800967,800970]
theorem up_part3_82 : Upper 3 part3_82 :=
  checked 3 part3_82 [mul v0 v220,add v1 v259,mul v0 v263,mul v0 v225,add v3 v259,mul v0 v176,add v5 v259,mul v0 v230,add v8 v259,mul v0 v177,div v226 v10,div v192 rep,div v14 v41,mul f v182,add v11 v199,minus v200 v14,div v183 v10,mul v2 v222,mul v4 v194,mul v4 v72,minus v252 v8,minus v252 v5,mul v4 v195,mul v4 v228,mul v4 v204,mul v4 v196,mul v4 v241,mul v4 v184,minus v252 v1,mul v4 v264] (by decide +kernel)
def part3_83 : List ℕ := [800972,800973,800974,800975,800977,800978,800979,800980,800982,800985,800988,800994,801000,801012,801030,801120,801241,801696,802566,805296,810000,814860,815760,816215,816426,816456,816471,816474,816476,816477]
theorem up_part3_83 : Upper 3 part3_83 :=
  checked 3 part3_83 [minus v252 f,minus v252 v2,minus v252 v0,minus v252 v7,add v7 v252,add v0 v252,add v2 v252,add f v252,mul v4 v249,add v1 v252,mul v4 v212,mul v4 v242,mul v4 v185,mul v4 v243,mul v4 v206,mul v4 v197,add v5 v252,add v8 v252,mul v4 v201,mul v4 v198,power 4 v168 f,div v174 rep,minus v115 v8,minus v115 v5,div v175 rep,minus v115 v3,div v219 rep,minus v115 v4,minus v115 f,minus v115 v2] (by decide +kernel)
def part3_84 : List ℕ := [816478,816479,816481,816482,816483,816484,816486,816489,816504,816534,816745,817200,818100,829440,834350,838584,846720,859256,870912,881280,884736,887040,889974,894321,896864,901098,905400,906480,906935,907140]
theorem up_part3_84 : Upper 3 part3_84 :=
  checked 3 part3_84 [minus v115 v0,div v265 rep,div v266 rep,add v0 v115,add v2 v115,add f v115,add v4 v115,div v220 rep,add v3 v115,div v176 rep,add v5 v115,add v8 v115,div v177 rep,div v192 dot,div v14 v45,minus v257 v11,mul v11 v267,add v11 v226,mul v11 v94,add v11 v183,power 3 v33 v2,mul v11 v130,mul v10 v231,add v11 v234,add v11 v235,mul v2 v210,div v174 dot,minus v200 v8,minus v200 v5,div v175 dot] (by decide +kernel)
def part3_85 : List ℕ := [907176,907185,907190,907191,907194,907195,907196,907197,907198,907199,907201,907202,907203,907204,907205,907206,907209,907210,907215,907224,907260,907465,907920,909000,917536,927360,933120,934472,943488,949976]
theorem up_part3_85 : Upper 3 part3_85 :=
  checked 3 part3_85 [minus v200 v3,div v260 dot,div v219 dot,minus v200 v1,minus v200 v4,div v236 dot,minus v200 f,minus v200 v2,minus v200 v0,div v268 dot,div v269 dot,add v0 v200,add v2 v200,add f v200,div v237 dot,add v4 v200,add v1 v200,div v220 dot,div v263 dot,add v3 v200,div v176 dot,add v5 v200,add v8 v200,div v177 dot,mul f v208,mul v11 v133,mul v8 v110,mul v14 v12,mul v11 v98,add v14 v115] (by decide +kernel)
def part3_86 : List ℕ := [955144,967680,970225,972081,992752,995328,1000000,1001220,1036800,1040696,1048576,1062882,1067968,1085440,1086480,1087845,1087920,1088375,1088568,1088613,1088616,1088622,1088628,1088631,1088634,1088636,1088637,1088638,1088639,1088641]
theorem up_part3_86 : Upper 3 part3_86 :=
  checked 3 part3_86 [minus v270 v14,mul v3 v128,power 2 v78 v0,minus v231 v11,mul v0 v226,mul v2 v192,power 6 v15 v4,div v199 dot,mul v0 v183,add v14 v200,power 10 f v15,mul v0 v234,mul v14 v13,mul v5 v151,mul v2 v174,mul v2 v229,minus v270 v8,minus v270 v5,mul v2 v175,mul v2 v224,minus v270 v3,mul v2 v260,mul v2 v219,minus v270 v1,mul v2 v236,minus v270 f,mul v2 v271,minus v270 v0,minus v270 v7,add v7 v270] (by decide +kernel)
def part3_87 : List ℕ := [1088642,1088643,1088644,1088646,1088649,1088652,1088658,1088664,1088667,1088712,1088905,1089360,1089435,1090800,1116846,1119744,1123600,1144800,1163856,1166400,1179360,1185921,1191016,1194984,1199079,1200744,1201199,1201248,1201383,1201410]
theorem up_part3_87 : Upper 3 part3_87 :=
  checked 3 part3_87 [add v0 v270,mul v2 v272,add f v270,mul v2 v237,add v1 v270,mul v2 v220,mul v2 v263,add v3 v270,mul v2 v225,mul v2 v176,add v5 v270,add v8 v270,mul v2 v230,mul v2 v177,div v226 rep,mul v3 v187,power 2 v70 v0,mul v4 v182,add v11 v252,div v183 rep,add v11 v115,power 4 v16 f,power 3 v35 v2,mul v1 v194,mul v1 v72,minus v257 v8,minus v257 v5,mul v1 v195,mul v1 v228,mul v1 v204] (by decide +kernel)
def part3_88 : List ℕ := [1201428,1201437,1201440,1201446,1201455,1201458,1201460,1201461,1201462,1201463,1201465,1201466,1201467,1201468,1201470,1201473,1201482,1201488,1201491,1201500,1201518,1201545,1201680,1201729,1202184,1203849,1207944,1209600,1222136,1224720]
theorem up_part3_88 : Upper 3 part3_88 :=
  checked 3 part3_88 [mul v1 v196,mul v1 v241,minus v257 v3,mul v1 v184,minus v257 v1,mul v1 v273,minus v257 f,minus v257 v2,minus v257 v0,minus v257 v7,minus v231 v14,add v0 v257,add v2 v257,add f v257,mul v1 v274,add v1 v257,mul v1 v212,add v3 v257,mul v1 v242,mul v1 v185,mul v1 v243,mul v1 v206,mul v1 v197,add v5 v257,add v8 v257,mul v1 v201,mul v1 v198,div v232 v2,add v14 v270,div v250 rep] (by decide +kernel)
def part3_89 : List ℕ := [1233792,1240940,1249920,1270080,1290240,1296000,1306368,1318024,1327104,1330560,1334241,1334696,1334880,1334937,1334952,1334955,1334957,1334958,1334959,1334960,1334962,1334963,1334964,1334965,1334967,1334970,1334985,1335226,1335600,1335681]
theorem up_part3_89 : Upper 3 part3_89 :=
  checked 3 part3_89 [mul v11 v107,div v226 dot,mul v11 v143,add v11 v200,mul v11 v145,div v183 dot,mul v11 v108,minus v253 v14,mul f v192,mul v11 v146,minus v231 v8,minus v231 v5,mul v8 v56,minus v231 v3,minus v231 v1,minus v231 v4,minus v231 f,minus v231 v2,minus v231 v0,div f v275,add v7 v231,add v0 v231,add v2 v231,add f v231,add v4 v231,add v1 v231,add v3 v231,add v5 v231,mul v5 v90,add v8 v231] (by decide +kernel)
def part3_90 : List ℕ := [1360800,1376304,1448640,1450460,1450800,1451255,1451424,1451484,1451496,1451504,1451508,1451511,1451512,1451514,1451516,1451517,1451518,1451519,1451521,1451522,1451523,1451524,1451526,1451528,1451529,1451532,1451536,1451544,1451556,1451616]
theorem up_part3_90 : Upper 3 part3_90 :=
  checked 3 part3_90 [div v250 dot,mul v4 v208,mul f v174,mul f v229,minus v253 v8,minus v253 v5,mul f v175,mul f v224,minus v253 v3,mul f v219,mul f v261,minus v253 v1,mul f v236,minus v253 v4,minus v253 f,minus v253 v2,minus v253 v0,minus v253 v7,add v7 v253,add v0 v253,add v2 v253,add f v253,add v4 v253,mul f v237,add v1 v253,mul f v262,mul f v220,add v3 v253,mul f v225,mul f v176] (by decide +kernel)
def part3_91 : List ℕ := [1451785,1452240,1452580,1454400,1468456,1468457,1489128,1555200,1564344,1572864,1585016,1594323,1596672,1601952,1612800,1632960,1663200,1679616,1685400,1693440,1697841,1717200,1728000,1735448,1738665,1771561,1802196,1814400,1837080,1935360]
theorem up_part3_91 : Upper 3 part3_91 :=
  checked 3 part3_91 [add v5 v253,add v8 v253,mul f v230,mul f v177,mul v14 v117,add v14 v231,mul v2 v226,mul v2 v183,add v11 v257,mul v4 v222,add v14 v253,power 13 v2 v21,mul v11 mixedF,mul f v199,mul rep v232,div v259 rep,div v207 v3,power 4 v17 f,mul v3 v188,mul v11 v217,add v11 v231,mul v1 v182,power 3 v36 v2,mul v14 v21,mul v5 v137,power 6 v117 v4,div v1 v276,mul v11 v9,div v115 rep,mul v11 v154] (by decide +kernel)
def part3_92 : List ℕ := [1953125,1985504,1990656]
theorem up_part3_92 : Upper 3 part3_92 :=
  checked 3 part3_92 [power 9 v9 v1,mul f v226,mul v4 v192] (by decide +kernel)
def entries3 := ((((((part3_0 ++ part3_1) ++ (part3_2 ++ (part3_3 ++ part3_4))) ++ ((part3_5 ++ (part3_6 ++ part3_7)) ++ (part3_8 ++ (part3_9 ++ part3_10)))) ++ (((part3_11 ++ (part3_12 ++ part3_13)) ++ (part3_14 ++ (part3_15 ++ part3_16))) ++ ((part3_17 ++ (part3_18 ++ part3_19)) ++ (part3_20 ++ (part3_21 ++ part3_22))))) ++ ((((part3_23 ++ part3_24) ++ (part3_25 ++ (part3_26 ++ part3_27))) ++ ((part3_28 ++ (part3_29 ++ part3_30)) ++ (part3_31 ++ (part3_32 ++ part3_33)))) ++ (((part3_34 ++ (part3_35 ++ part3_36)) ++ (part3_37 ++ (part3_38 ++ part3_39))) ++ ((part3_40 ++ (part3_41 ++ part3_42)) ++ (part3_43 ++ (part3_44 ++ part3_45)))))) ++ (((((part3_46 ++ part3_47) ++ (part3_48 ++ (part3_49 ++ part3_50))) ++ ((part3_51 ++ (part3_52 ++ part3_53)) ++ (part3_54 ++ (part3_55 ++ part3_56)))) ++ (((part3_57 ++ (part3_58 ++ part3_59)) ++ (part3_60 ++ (part3_61 ++ part3_62))) ++ ((part3_63 ++ (part3_64 ++ part3_65)) ++ (part3_66 ++ (part3_67 ++ part3_68))))) ++ ((((part3_69 ++ (part3_70 ++ part3_71)) ++ (part3_72 ++ (part3_73 ++ part3_74))) ++ ((part3_75 ++ (part3_76 ++ part3_77)) ++ (part3_78 ++ (part3_79 ++ part3_80)))) ++ (((part3_81 ++ (part3_82 ++ part3_83)) ++ (part3_84 ++ (part3_85 ++ part3_86))) ++ ((part3_87 ++ (part3_88 ++ part3_89)) ++ (part3_90 ++ (part3_91 ++ part3_92)))))))
theorem upper3 : Upper 3 entries3 := ((((((up_part3_0 |>.join up_part3_1) |>.join (up_part3_2 |>.join (up_part3_3 |>.join up_part3_4))) |>.join ((up_part3_5 |>.join (up_part3_6 |>.join up_part3_7)) |>.join (up_part3_8 |>.join (up_part3_9 |>.join up_part3_10)))) |>.join (((up_part3_11 |>.join (up_part3_12 |>.join up_part3_13)) |>.join (up_part3_14 |>.join (up_part3_15 |>.join up_part3_16))) |>.join ((up_part3_17 |>.join (up_part3_18 |>.join up_part3_19)) |>.join (up_part3_20 |>.join (up_part3_21 |>.join up_part3_22))))) |>.join ((((up_part3_23 |>.join up_part3_24) |>.join (up_part3_25 |>.join (up_part3_26 |>.join up_part3_27))) |>.join ((up_part3_28 |>.join (up_part3_29 |>.join up_part3_30)) |>.join (up_part3_31 |>.join (up_part3_32 |>.join up_part3_33)))) |>.join (((up_part3_34 |>.join (up_part3_35 |>.join up_part3_36)) |>.join (up_part3_37 |>.join (up_part3_38 |>.join up_part3_39))) |>.join ((up_part3_40 |>.join (up_part3_41 |>.join up_part3_42)) |>.join (up_part3_43 |>.join (up_part3_44 |>.join up_part3_45)))))) |>.join (((((up_part3_46 |>.join up_part3_47) |>.join (up_part3_48 |>.join (up_part3_49 |>.join up_part3_50))) |>.join ((up_part3_51 |>.join (up_part3_52 |>.join up_part3_53)) |>.join (up_part3_54 |>.join (up_part3_55 |>.join up_part3_56)))) |>.join (((up_part3_57 |>.join (up_part3_58 |>.join up_part3_59)) |>.join (up_part3_60 |>.join (up_part3_61 |>.join up_part3_62))) |>.join ((up_part3_63 |>.join (up_part3_64 |>.join up_part3_65)) |>.join (up_part3_66 |>.join (up_part3_67 |>.join up_part3_68))))) |>.join ((((up_part3_69 |>.join (up_part3_70 |>.join up_part3_71)) |>.join (up_part3_72 |>.join (up_part3_73 |>.join up_part3_74))) |>.join ((up_part3_75 |>.join (up_part3_76 |>.join up_part3_77)) |>.join (up_part3_78 |>.join (up_part3_79 |>.join up_part3_80)))) |>.join (((up_part3_81 |>.join (up_part3_82 |>.join up_part3_83)) |>.join (up_part3_84 |>.join (up_part3_85 |>.join up_part3_86))) |>.join ((up_part3_87 |>.join (up_part3_88 |>.join up_part3_89)) |>.join (up_part3_90 |>.join (up_part3_91 |>.join up_part3_92)))))))
#print axioms upper3
end ThreeFours.Batch
