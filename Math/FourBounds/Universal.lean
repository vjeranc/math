import Math.FourBounds.Data
/-! Global upper bounds for the original real-valued expression grammar. -/
namespace ThreeFours.Tape
open Data
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 300000

theorem Good.weaken {b k d t e} (g : Good b k d t) (h : d ≤ e) : Good b k e t := by
  intro i ht
  obtain ⟨z,l,w,f⟩ := g i ht
  exact ⟨z,l.trans h,w,f⟩

theorem start4 : Range 4 877 :=
  (tile_good (b:=2048) (by decide) ok_window).range (by decide +kernel) (by decide)

theorem b265 : Writes 1 ((265:ℕ):ℝ) := Batch.v5.nat (by decide +kernel)
theorem b720 : Writes 1 ((720:ℕ):ℝ) := Batch.v8.nat (by decide +kernel)
theorem b133496 : Writes 1 ((133496:ℕ):ℝ) := Batch.v14.nat (by decide +kernel)

theorem start5 : Range 5 1597 := by
  intro n hn
  by_cases h : n ≤ 877
  · exact pad (start4 n h) (by decide)
  have w := (start4 (n-720) (by omega)).add b720
  rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : 720 ≤ n)] at w
  exact w

theorem residue265 : Complete 265 3 1438 :=
  (tile_good (by decide : 0 < 265) ok_small265).complete (by decide +kernel)
theorem residue720 : Complete 720 3 230000000000000000000000 :=
  (tile_good (by decide : 0 < 720) ok_small720).complete (by decide +kernel)

theorem digits : Complete 133496 5 41000000000 := by
  have a := tile_good (by decide : 0 < 133496) src3_ok
  have p := spread_good (by decide) a src2_ok
  have f := (p.weaken (e:=41000000000) (by decide)).join (tile_good (by decide) ok_extra)
  exact f.complete (by decide +kernel)

theorem small_tower (t : ℕ) : Range (4+4*t) (871 * 265^t + 6) :=
  tower (by decide) b265 residue265 (a:=6) (c:=871) start4 (by decide) t

theorem start9 : Range 9 421621 :=
  tower (by decide) b265 residue265 (a:=6) (c:=1591) start5 (by decide) 1

/-- Uniform in the integer and the digit budget. -/
theorem six_step (t : ℕ) : Range (9+6*t) (114493 * 133496^t + 307128) :=
  tower (by decide) b133496 digits (a:=307128) (c:=114493) start9 (by decide) t

theorem for_budget {k n : ℕ} (h : 9 ≤ k)
    (bound : n ≤ 114493 * 133496^((k-9)/6) + 307128) : Writes k (n:ℝ) :=
  pad (six_step _ n bound) (by omega)

#print axioms start4
#print axioms start5
#print axioms residue720
#print axioms digits
#print axioms small_tower
#print axioms six_step
#print axioms for_budget
end ThreeFours.Tape
