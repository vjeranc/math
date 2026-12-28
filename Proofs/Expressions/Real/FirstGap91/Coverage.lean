import Math.ThreeFours.Rational

/-! Witnesses for 99 of the first 100 integers. The omitted input, 91,
is excluded in Proofs.Expressions.Real.MinimumFor91. The proof uses no transcendence theorem.
In the comments F, D and s denote factorial, subfactorial and square
root. r4 denotes 0.444... and 4.r4 denotes 4.444... . -/
namespace ThreeFours.Coverage

private theorem four : QWrites 1 4 := .lit (by norm_num [Literal])
private theorem point : QWrites 1 (2/5) := .lit (by norm_num [Literal])
private theorem rep : QWrites 1 (4/9) := .lit (by norm_num [Literal])
private theorem pair : QWrites 2 44 := .lit (by norm_num [Literal])
private theorem mixed : QWrites 2 (22/5) := .lit (by norm_num [Literal])
private theorem mixrep : QWrites 2 (40/9) := .lit (by norm_num [Literal])

variable {i j : ℕ} {a b : ℚ}
private theorem root (r : ℚ) (w : QWrites i a) (e : a = r^2) (h : 0 ≤ r) :
    QWrites i r := .sqrt (e ▸ w) h
private theorem fact (n : ℕ) (w : QWrites i a) (e : a = n) :
    QWrites i n.factorial := .fact (e ▸ w)
private theorem subfact (n : ℕ) (w : QWrites i a) (e : a = n) :
    QWrites i (numDerangements n) := .der (e ▸ w)
private theorem power (v : ℚ) (w : QWrites i a) (t : QWrites j b)
    (h : 0 < a) (k : 0 ≤ v) (e : v^b.den = a^b.num) :
    QWrites (i+j) v := .pow w t h k e

private theorem finish (n : ℕ) (w : QWrites 3 a) (e : a = n) : Writes 3 n := by
  rw [e] at w
  simpa using w.writes

-- 1 = ((4/4)^4)
private theorem at1 : Writes 3 (1 : ℕ) :=
  finish 1 (power 1 (QWrites.div four four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

-- 2 = ((4+4)/4)
private theorem at2 : Writes 3 (2 : ℕ) :=
  finish 2 (QWrites.div (QWrites.add four four) four (by decide +kernel)) (by decide +kernel)

-- 3 = (4-(4/4))
private theorem at3 : Writes 3 (3 : ℕ) :=
  finish 3 (QWrites.sub four (QWrites.div four four (by decide +kernel))) (by decide +kernel)

-- 4 = (4.4-.4)
private theorem at4 : Writes 3 (4 : ℕ) :=
  finish 4 (QWrites.sub mixed point) (by decide +kernel)

-- 5 = (4+(4/4))
private theorem at5 : Writes 3 (5 : ℕ) :=
  finish 5 (QWrites.add four (QWrites.div four four (by decide +kernel))) (by decide +kernel)

-- 6 = ((4/.4)-4)
private theorem at6 : Writes 3 (6 : ℕ) :=
  finish 6 (QWrites.sub (QWrites.div four point (by decide +kernel)) four) (by decide +kernel)

-- 7 = ((4+F(4))/4)
private theorem at7 : Writes 3 (7 : ℕ) :=
  finish 7 (QWrites.div (QWrites.add four (fact 4 four (by decide +kernel))) four (by decide +kernel)) (by decide +kernel)

-- 8 = ((4-r4)/r4)
private theorem at8 : Writes 3 (8 : ℕ) :=
  finish 8 (QWrites.div (QWrites.sub four rep) rep (by decide +kernel)) (by decide +kernel)

-- 9 = D((4.4-.4))
private theorem at9 : Writes 3 (9 : ℕ) :=
  finish 9 (subfact 4 (QWrites.sub mixed point) (by decide +kernel)) (by decide +kernel)

-- 10 = (4.r4/r4)
private theorem at10 : Writes 3 (10 : ℕ) :=
  finish 10 (QWrites.div mixrep rep (by decide +kernel)) (by decide +kernel)

-- 11 = (44/4)
private theorem at11 : Writes 3 (11 : ℕ) :=
  finish 11 (QWrites.div pair four (by decide +kernel)) (by decide +kernel)

-- 12 = (4+(4+4))
private theorem at12 : Writes 3 (12 : ℕ) :=
  finish 12 (QWrites.add four (QWrites.add four four)) (by decide +kernel)

-- 13 = (4+(4/r4))
private theorem at13 : Writes 3 (13 : ℕ) :=
  finish 13 (QWrites.add four (QWrites.div four rep (by decide +kernel))) (by decide +kernel)

-- 14 = (4+(4/.4))
private theorem at14 : Writes 3 (14 : ℕ) :=
  finish 14 (QWrites.add four (QWrites.div four point (by decide +kernel))) (by decide +kernel)

-- 15 = ((F(4)/.4)/4)
private theorem at15 : Writes 3 (15 : ℕ) :=
  finish 15 (QWrites.div (QWrites.div (fact 4 four (by decide +kernel)) point (by decide +kernel)) four (by decide +kernel)) (by decide +kernel)

-- 16 = (4*s((4*4)))
private theorem at16 : Writes 3 (16 : ℕ) :=
  finish 16 (QWrites.mul four (root 4 (QWrites.mul four four) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 17 = (4+(4+D(4)))
private theorem at17 : Writes 3 (17 : ℕ) :=
  finish 17 (QWrites.add four (QWrites.add four (subfact 4 four (by decide +kernel)))) (by decide +kernel)

-- 18 = ((4+4)/r4)
private theorem at18 : Writes 3 (18 : ℕ) :=
  finish 18 (QWrites.div (QWrites.add four four) rep (by decide +kernel)) (by decide +kernel)

-- 19 = (D(4)+(4/.4))
private theorem at19 : Writes 3 (19 : ℕ) :=
  finish 19 (QWrites.add (subfact 4 four (by decide +kernel)) (QWrites.div four point (by decide +kernel))) (by decide +kernel)

-- 20 = (4+(4*4))
private theorem at20 : Writes 3 (20 : ℕ) :=
  finish 20 (QWrites.add four (QWrites.mul four four)) (by decide +kernel)

-- 21 = (F(4)-s((4/r4)))
private theorem at21 : Writes 3 (21 : ℕ) :=
  finish 21 (QWrites.sub (fact 4 four (by decide +kernel)) (root 3 (QWrites.div four rep (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 22 = (44/s(4))
private theorem at22 : Writes 3 (22 : ℕ) :=
  finish 22 (QWrites.div pair (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

-- 23 = (F(4)-(4/4))
private theorem at23 : Writes 3 (23 : ℕ) :=
  finish 23 (QWrites.sub (fact 4 four (by decide +kernel)) (QWrites.div four four (by decide +kernel))) (by decide +kernel)

-- 24 = F((4.4-.4))
private theorem at24 : Writes 3 (24 : ℕ) :=
  finish 24 (fact 4 (QWrites.sub mixed point) (by decide +kernel)) (by decide +kernel)

-- 25 = (4/(.4*.4))
private theorem at25 : Writes 3 (25 : ℕ) :=
  finish 25 (QWrites.div four (QWrites.mul point point) (by decide +kernel)) (by decide +kernel)

-- 26 = (4+(F(4)-s(4)))
private theorem at26 : Writes 3 (26 : ℕ) :=
  finish 26 (QWrites.add four (QWrites.sub (fact 4 four (by decide +kernel)) (root 2 four (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

-- 27 = (F(4)/(r4+r4))
private theorem at27 : Writes 3 (27 : ℕ) :=
  finish 27 (QWrites.div (fact 4 four (by decide +kernel)) (QWrites.add rep rep) (by decide +kernel)) (by decide +kernel)

-- 28 = (4+F(s((4*4))))
private theorem at28 : Writes 3 (28 : ℕ) :=
  finish 28 (QWrites.add four (fact 4 (root 4 (QWrites.mul four four) (by decide +kernel) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 29 = ((F(4)+D(4))-4)
private theorem at29 : Writes 3 (29 : ℕ) :=
  finish 29 (QWrites.sub (QWrites.add (fact 4 four (by decide +kernel)) (subfact 4 four (by decide +kernel))) four) (by decide +kernel)

-- 30 = (F(4)/(.4+.4))
private theorem at30 : Writes 3 (30 : ℕ) :=
  finish 30 (QWrites.div (fact 4 four (by decide +kernel)) (QWrites.add point point) (by decide +kernel)) (by decide +kernel)

-- 31 = (4+(F(4)+s(D(4))))
private theorem at31 : Writes 3 (31 : ℕ) :=
  finish 31 (QWrites.add four (QWrites.add (fact 4 four (by decide +kernel)) (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

-- 32 = (4*(4+4))
private theorem at32 : Writes 3 (32 : ℕ) :=
  finish 32 (QWrites.mul four (QWrites.add four four)) (by decide +kernel)

-- 33 = (F(4)+(4/r4))
private theorem at33 : Writes 3 (33 : ℕ) :=
  finish 33 (QWrites.add (fact 4 four (by decide +kernel)) (QWrites.div four rep (by decide +kernel))) (by decide +kernel)

-- 34 = (F(4)+(4/.4))
private theorem at34 : Writes 3 (34 : ℕ) :=
  finish 34 (QWrites.add (fact 4 four (by decide +kernel)) (QWrites.div four point (by decide +kernel))) (by decide +kernel)

-- 35 = (44-D(4))
private theorem at35 : Writes 3 (35 : ℕ) :=
  finish 35 (QWrites.sub pair (subfact 4 four (by decide +kernel))) (by decide +kernel)

-- 36 = (4*(4/r4))
private theorem at36 : Writes 3 (36 : ℕ) :=
  finish 36 (QWrites.mul four (QWrites.div four rep (by decide +kernel))) (by decide +kernel)

-- 37 = (4+(F(4)+D(4)))
private theorem at37 : Writes 3 (37 : ℕ) :=
  finish 37 (QWrites.add four (QWrites.add (fact 4 four (by decide +kernel)) (subfact 4 four (by decide +kernel)))) (by decide +kernel)

-- 38 = (s(4)+(4*D(4)))
private theorem at38 : Writes 3 (38 : ℕ) :=
  finish 38 (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) (QWrites.mul four (subfact 4 four (by decide +kernel)))) (by decide +kernel)

-- 39 = (F(4)+(F(4)-D(4)))
private theorem at39 : Writes 3 (39 : ℕ) :=
  finish 39 (QWrites.add (fact 4 four (by decide +kernel)) (QWrites.sub (fact 4 four (by decide +kernel)) (subfact 4 four (by decide +kernel)))) (by decide +kernel)

-- 40 = (44-4)
private theorem at40 : Writes 3 (40 : ℕ) :=
  finish 40 (QWrites.sub pair four) (by decide +kernel)

-- 41 = (44-s(D(4)))
private theorem at41 : Writes 3 (41 : ℕ) :=
  finish 41 (QWrites.sub pair (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 42 = (44-s(4))
private theorem at42 : Writes 3 (42 : ℕ) :=
  finish 42 (QWrites.sub pair (root 2 four (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 43 = (44-D(s(4)))
private theorem at43 : Writes 3 (43 : ℕ) :=
  finish 43 (QWrites.sub pair (subfact 2 (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 44 = s(s((44^4)))
private theorem at44 : Writes 3 (44 : ℕ) :=
  finish 44 (root 44 (root 1936 (power 3748096 pair four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

-- 45 = (D(s(4))+44)
private theorem at45 : Writes 3 (45 : ℕ) :=
  finish 45 (QWrites.add (subfact 2 (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel)) pair) (by decide +kernel)

-- 46 = (s(4)+44)
private theorem at46 : Writes 3 (46 : ℕ) :=
  finish 46 (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) pair) (by decide +kernel)

-- 47 = (s(D(4))+44)
private theorem at47 : Writes 3 (47 : ℕ) :=
  finish 47 (QWrites.add (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) pair) (by decide +kernel)

-- 48 = (4+44)
private theorem at48 : Writes 3 (48 : ℕ) :=
  finish 48 (QWrites.add four pair) (by decide +kernel)

-- 49 = s(((4+s(D(4)))^4))
private theorem at49 : Writes 3 (49 : ℕ) :=
  finish 49 (root 49 (power 2401 (QWrites.add four (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel))) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

-- 50 = ((F(4)/r4)-4)
private theorem at50 : Writes 3 (50 : ℕ) :=
  finish 50 (QWrites.sub (QWrites.div (fact 4 four (by decide +kernel)) rep (by decide +kernel)) four) (by decide +kernel)

-- 51 = ((F(4)/.4)-D(4))
private theorem at51 : Writes 3 (51 : ℕ) :=
  finish 51 (QWrites.sub (QWrites.div (fact 4 four (by decide +kernel)) point (by decide +kernel)) (subfact 4 four (by decide +kernel))) (by decide +kernel)

-- 52 = (4*(4+D(4)))
private theorem at52 : Writes 3 (52 : ℕ) :=
  finish 52 (QWrites.mul four (QWrites.add four (subfact 4 four (by decide +kernel)))) (by decide +kernel)

-- 53 = (D(4)+44)
private theorem at53 : Writes 3 (53 : ℕ) :=
  finish 53 (QWrites.add (subfact 4 four (by decide +kernel)) pair) (by decide +kernel)

-- 54 = ((F(4)*D(4))/4)
private theorem at54 : Writes 3 (54 : ℕ) :=
  finish 54 (QWrites.div (QWrites.mul (fact 4 four (by decide +kernel)) (subfact 4 four (by decide +kernel))) four (by decide +kernel)) (by decide +kernel)

-- 55 = ((F(4)+r4)/r4)
private theorem at55 : Writes 3 (55 : ℕ) :=
  finish 55 (QWrites.div (QWrites.add (fact 4 four (by decide +kernel)) rep) rep (by decide +kernel)) (by decide +kernel)

-- 56 = ((F(4)/.4)-4)
private theorem at56 : Writes 3 (56 : ℕ) :=
  finish 56 (QWrites.sub (QWrites.div (fact 4 four (by decide +kernel)) point (by decide +kernel)) four) (by decide +kernel)

-- 57 = (s((D(4)^4))-F(4))
private theorem at57 : Writes 3 (57 : ℕ) :=
  finish 57 (QWrites.sub (root 81 (power 6561 (subfact 4 four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (fact 4 four (by decide +kernel))) (by decide +kernel)

-- 58 = (4+(F(4)/r4))
private theorem at58 : Writes 3 (58 : ℕ) :=
  finish 58 (QWrites.add four (QWrites.div (fact 4 four (by decide +kernel)) rep (by decide +kernel))) (by decide +kernel)

-- 59 = ((F(4)-.4)/.4)
private theorem at59 : Writes 3 (59 : ℕ) :=
  finish 59 (QWrites.div (QWrites.sub (fact 4 four (by decide +kernel)) point) point (by decide +kernel)) (by decide +kernel)

-- 60 = ((4^s(D(4)))-4)
private theorem at60 : Writes 3 (60 : ℕ) :=
  finish 60 (QWrites.sub (power 64 four (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) four) (by decide +kernel)

-- 61 = ((F(4)+.4)/.4)
private theorem at61 : Writes 3 (61 : ℕ) :=
  finish 61 (QWrites.div (QWrites.add (fact 4 four (by decide +kernel)) point) point (by decide +kernel)) (by decide +kernel)

-- 62 = (s(4)+(F(4)/.4))
private theorem at62 : Writes 3 (62 : ℕ) :=
  finish 62 (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) (QWrites.div (fact 4 four (by decide +kernel)) point (by decide +kernel))) (by decide +kernel)

-- 63 = ((4+F(4))/r4)
private theorem at63 : Writes 3 (63 : ℕ) :=
  finish 63 (QWrites.div (QWrites.add four (fact 4 four (by decide +kernel))) rep (by decide +kernel)) (by decide +kernel)

-- 64 = (4*(4*4))
private theorem at64 : Writes 3 (64 : ℕ) :=
  finish 64 (QWrites.mul four (QWrites.mul four four)) (by decide +kernel)

-- 65 = ((s(4)+F(4))/.4)
private theorem at65 : Writes 3 (65 : ℕ) :=
  finish 65 (QWrites.div (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) (fact 4 four (by decide +kernel))) point (by decide +kernel)) (by decide +kernel)

-- 66 = (44/s(r4))
private theorem at66 : Writes 3 (66 : ℕ) :=
  finish 66 (QWrites.div pair (root (2/3) rep (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

-- 67 = (s(D(4))+(4^s(D(4))))
private theorem at67 : Writes 3 (67 : ℕ) :=
  finish 67 (QWrites.add (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (power 64 four (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 68 = (F(4)+44)
private theorem at68 : Writes 3 (68 : ℕ) :=
  finish 68 (QWrites.add (fact 4 four (by decide +kernel)) pair) (by decide +kernel)

-- 69 = (D(4)+(F(4)/.4))
private theorem at69 : Writes 3 (69 : ℕ) :=
  finish 69 (QWrites.add (subfact 4 four (by decide +kernel)) (QWrites.div (fact 4 four (by decide +kernel)) point (by decide +kernel))) (by decide +kernel)

-- 70 = ((4+F(4))/.4)
private theorem at70 : Writes 3 (70 : ℕ) :=
  finish 70 (QWrites.div (QWrites.add four (fact 4 four (by decide +kernel))) point (by decide +kernel)) (by decide +kernel)

-- 71 = ((F(4)*s(D(4)))-D(s(4)))
private theorem at71 : Writes 3 (71 : ℕ) :=
  finish 71 (QWrites.sub (QWrites.mul (fact 4 four (by decide +kernel)) (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (subfact 2 (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 72 = (D(4)*(4+4))
private theorem at72 : Writes 3 (72 : ℕ) :=
  finish 72 (QWrites.mul (subfact 4 four (by decide +kernel)) (QWrites.add four four)) (by decide +kernel)

-- 73 = (D(4)+(4^s(D(4))))
private theorem at73 : Writes 3 (73 : ℕ) :=
  finish 73 (QWrites.add (subfact 4 four (by decide +kernel)) (power 64 four (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 74 = (s(4)+(F(4)*s(D(4))))
private theorem at74 : Writes 3 (74 : ℕ) :=
  finish 74 (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) (QWrites.mul (fact 4 four (by decide +kernel)) (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

-- 75 = (D(4)*(D(4)-s(r4)))
private theorem at75 : Writes 3 (75 : ℕ) :=
  finish 75 (QWrites.mul (subfact 4 four (by decide +kernel)) (QWrites.sub (subfact 4 four (by decide +kernel)) (root (2/3) rep (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

-- 76 = (4+(F(4)*s(D(4))))
private theorem at76 : Writes 3 (76 : ℕ) :=
  finish 76 (QWrites.add four (QWrites.mul (fact 4 four (by decide +kernel)) (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

-- 77 = (s((D(4)^4))-4)
private theorem at77 : Writes 3 (77 : ℕ) :=
  finish 77 (QWrites.sub (root 81 (power 6561 (subfact 4 four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) four) (by decide +kernel)

-- 78 = (F(4)+(F(4)/r4))
private theorem at78 : Writes 3 (78 : ℕ) :=
  finish 78 (QWrites.add (fact 4 four (by decide +kernel)) (QWrites.div (fact 4 four (by decide +kernel)) rep (by decide +kernel))) (by decide +kernel)

-- 79 = (s((D(4)^4))-s(4))
private theorem at79 : Writes 3 (79 : ℕ) :=
  finish 79 (QWrites.sub (root 81 (power 6561 (subfact 4 four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (root 2 four (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 80 = (4*(F(4)-4))
private theorem at80 : Writes 3 (80 : ℕ) :=
  finish 80 (QWrites.mul four (QWrites.sub (fact 4 four (by decide +kernel)) four)) (by decide +kernel)

-- 81 = s(((4/r4)^4))
private theorem at81 : Writes 3 (81 : ℕ) :=
  finish 81 (root 81 (power 6561 (QWrites.div four rep (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

-- 82 = (D(s(4))+s((D(4)^4)))
private theorem at82 : Writes 3 (82 : ℕ) :=
  finish 82 (QWrites.add (subfact 2 (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (root 81 (power 6561 (subfact 4 four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 83 = (s(4)+s((D(4)^4)))
private theorem at83 : Writes 3 (83 : ℕ) :=
  finish 83 (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) (root 81 (power 6561 (subfact 4 four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 84 = (F(4)+(F(4)/.4))
private theorem at84 : Writes 3 (84 : ℕ) :=
  finish 84 (QWrites.add (fact 4 four (by decide +kernel)) (QWrites.div (fact 4 four (by decide +kernel)) point (by decide +kernel))) (by decide +kernel)

-- 85 = (4+s((D(4)^4)))
private theorem at85 : Writes 3 (85 : ℕ) :=
  finish 85 (QWrites.add four (root 81 (power 6561 (subfact 4 four (by decide +kernel)) four (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 86 = (F(s(D(4)))+(F(F(s(D(4))))/D(4)))
private theorem at86 : Writes 3 (86 : ℕ) :=
  finish 86 (QWrites.add (fact 3 (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (QWrites.div (fact 6 (fact 3 (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (subfact 4 four (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 87 = ((4*F(4))-D(4))
private theorem at87 : Writes 3 (87 : ℕ) :=
  finish 87 (QWrites.sub (QWrites.mul four (fact 4 four (by decide +kernel))) (subfact 4 four (by decide +kernel))) (by decide +kernel)

-- 88 = (s(4)*44)
private theorem at88 : Writes 3 (88 : ℕ) :=
  finish 88 (QWrites.mul (root 2 four (by decide +kernel) (by decide +kernel)) pair) (by decide +kernel)

-- 89 = (D(4)+(F(F(s(D(4))))/D(4)))
private theorem at89 : Writes 3 (89 : ℕ) :=
  finish 89 (QWrites.add (subfact 4 four (by decide +kernel)) (QWrites.div (fact 6 (fact 3 (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (subfact 4 four (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 90 = (4/(r4-.4))
private theorem at90 : Writes 3 (90 : ℕ) :=
  finish 90 (QWrites.div four (QWrites.sub rep point) (by decide +kernel)) (by decide +kernel)

-- 92 = ((4*F(4))-4)
private theorem at92 : Writes 3 (92 : ℕ) :=
  finish 92 (QWrites.sub (QWrites.mul four (fact 4 four (by decide +kernel))) four) (by decide +kernel)

-- 93 = ((4*F(4))-s(D(4)))
private theorem at93 : Writes 3 (93 : ℕ) :=
  finish 93 (QWrites.sub (QWrites.mul four (fact 4 four (by decide +kernel))) (root 3 (subfact 4 four (by decide +kernel)) (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 94 = ((4*F(4))-s(4))
private theorem at94 : Writes 3 (94 : ℕ) :=
  finish 94 (QWrites.sub (QWrites.mul four (fact 4 four (by decide +kernel))) (root 2 four (by decide +kernel) (by decide +kernel))) (by decide +kernel)

-- 95 = ((4*F(4))-D(s(4)))
private theorem at95 : Writes 3 (95 : ℕ) :=
  finish 95 (QWrites.sub (QWrites.mul four (fact 4 four (by decide +kernel))) (subfact 2 (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 96 = (4*F(s((4*4))))
private theorem at96 : Writes 3 (96 : ℕ) :=
  finish 96 (QWrites.mul four (fact 4 (root 4 (QWrites.mul four four) (by decide +kernel) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)

-- 97 = (D(s(4))+(4*F(4)))
private theorem at97 : Writes 3 (97 : ℕ) :=
  finish 97 (QWrites.add (subfact 2 (root 2 four (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (QWrites.mul four (fact 4 four (by decide +kernel)))) (by decide +kernel)

-- 98 = (s(4)+(4*F(4)))
private theorem at98 : Writes 3 (98 : ℕ) :=
  finish 98 (QWrites.add (root 2 four (by decide +kernel) (by decide +kernel)) (QWrites.mul four (fact 4 four (by decide +kernel)))) (by decide +kernel)

-- 99 = (44/r4)
private theorem at99 : Writes 3 (99 : ℕ) :=
  finish 99 (QWrites.div pair rep (by decide +kernel)) (by decide +kernel)

-- 100 = (4+(4*F(4)))
private theorem at100 : Writes 3 (100 : ℕ) :=
  finish 100 (QWrites.add four (QWrites.mul four (fact 4 four (by decide +kernel)))) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem first_hundred (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 100) (skip : n ≠ 91) :
    Writes 3 n := by
  interval_cases n
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29
  · exact at30
  · exact at31
  · exact at32
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47
  · exact at48
  · exact at49
  · exact at50
  · exact at51
  · exact at52
  · exact at53
  · exact at54
  · exact at55
  · exact at56
  · exact at57
  · exact at58
  · exact at59
  · exact at60
  · exact at61
  · exact at62
  · exact at63
  · exact at64
  · exact at65
  · exact at66
  · exact at67
  · exact at68
  · exact at69
  · exact at70
  · exact at71
  · exact at72
  · exact at73
  · exact at74
  · exact at75
  · exact at76
  · exact at77
  · exact at78
  · exact at79
  · exact at80
  · exact at81
  · exact at82
  · exact at83
  · exact at84
  · exact at85
  · exact at86
  · exact at87
  · exact at88
  · exact at89
  · exact at90
  · exact (skip rfl).elim
  · exact at92
  · exact at93
  · exact at94
  · exact at95
  · exact at96
  · exact at97
  · exact at98
  · exact at99
  · exact at100

end ThreeFours.Coverage
