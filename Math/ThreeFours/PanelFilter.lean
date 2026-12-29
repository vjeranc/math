import Math.ThreeFours.SquaringOrbits

/-! The finite residue filter for the three-fours search.
The main table contains sums, products, quotients and integral powers.
Fractional powers have a separate numerator table. The conditions below
allow arbitrary overestimates in the preliminary tests. -/

namespace ThreeFours.QDomain.Depth.Panel
set_option autoImplicit false
set_option maxRecDepth 8192
variable {M a d : ℕ}

abbrev V (M : ℕ) := ZMod M

/-- An eligible element must lie in the projected image on each selected
coordinate. This definition also allows projections onto pairs of primes. -/
def imageTest (qs : List ℕ) (i : ℕ) (y : V M) : Prop :=
  ∀ q ∈ qs, ∀ h : q ∣ M, ∃ t : V q, sqIter t i = ZMod.castHom h (ZMod q) y

private theorem project (x : V M) {q : ℕ} (h : q ∣ M) (i : ℕ) :
    sqIter (ZMod.castHom h (ZMod q) x) i = ZMod.castHom h (ZMod q) (sqIter x i) := by
  rw [sqIter_eq,sqIter_eq,map_pow]

private theorem image (qs : List ℕ) (i : ℕ) (x : V M) : imageTest qs i (sqIter x i) :=
  fun _ _ h => ⟨_,project x h i⟩

/-- Overestimate of the cycle keys inserted in a rejection filter. -/
def cycleKeys (qs : List ℕ) (a d : ℕ) (table : Set (V M)) : Set (V M) :=
  {z | ∃ y ∈ table, imageTest qs a y ∧ ∃ j < d, sqIter y j = z}

theorem cycle_insert {x y : V M} (qs : List ℕ) (hd : 0 < d)
    (wrap : sqIter x (a+d) = sqIter x a) (table : Set (V M))
    (h : y ∈ table) (hit : ∃ i, sqIter x i = y) :
    (∃ i < a, sqIter x i = y) ∨ sqIter x a ∈ cycleKeys qs a d table := by
  rcases (reaches_iff hd wrap).mp hit with early|⟨per,j,hj,e⟩
  · exact .inl early
  have eq : sqIter (sqIter x (d-j)) a = y := by
    rw [← sqIter_add, Nat.add_comm, sqIter_add, ← e, ← sqIter_add, Nat.add_sub_of_le hj.le, per]
  exact .inr ⟨y,h,eq ▸ image qs a (sqIter x (d-j)),j,hj,e⟩

def fractional (small : Set (V M)) (x : V M) :=
  ∃ e ∈ [3,5,9], x^(e:ℕ) ∈ small

/-- Pull back a fractional-power test on each joint projection. Different
projections may see different witnesses. The exact test still requires one. -/
def pullback (qs : List ℕ) (bound : ℕ) (small : Set (V M)) (x : V M) :=
  ∀ q ∈ qs, ∀ h : q ∣ M, ∃ e ∈ [3,5,9], ∃ i < bound, ∃ y ∈ small,
    sqIter ((ZMod.castHom h (ZMod q) x)^(e:ℕ)) i = ZMod.castHom h (ZMod q) y

theorem project_fraction {x : V M} {i bound : ℕ} {small : Set (V M)}
    (qs : List ℕ) (hi : i < bound) (h : fractional small (sqIter x i)) :
    pullback qs bound small x := by
  obtain ⟨e,he,h⟩ := h
  intro q _ dv
  refine ⟨e,he,i,hi,_,h,?_⟩
  rw [map_pow,← project x dv,sqIter_eq,sqIter_eq,← pow_mul,Nat.mul_comm,pow_mul]

def scan (bound : ℕ) (table small : Set (V M)) (x : V M) :=
  ∃ i < bound, sqIter x i ∈ table ∨ fractional small (sqIter x i)

/-- Rechecking potential hits in the exact table gives the original answer.
The first test uses the square image after depth zero. For the rest, the
two fast tests only need to contain every key inserted by the construction. -/
theorem filtered_scan_iff {x : V M} {table small : Set (V M)}
    (qs pairs : List ℕ) (hd : 0 < d) (wrap : sqIter x (a+d) = sqIter x a)
    {cycle fraction : Set (V M)} (hc : cycleKeys qs a d table ⊆ cycle)
    (hf : ∀ z, pullback pairs (a+d) small z → z ∈ fraction) :
    scan (a+d) table small x ↔
      (∃ i < a, (i = 0 ∨ imageTest qs 1 (sqIter x i)) ∧ sqIter x i ∈ table) ∨
      ((sqIter x a ∈ cycle ∨ x ∈ fraction) ∧ scan (a+d) table small x) := by
  constructor
  · intro hit
    obtain ⟨i,hi,h|h⟩ := hit
    · rcases cycle_insert qs hd wrap table h ⟨i,rfl⟩ with ⟨k,hk,e⟩|later
      · refine .inl ⟨k,hk,?_,e.symm ▸ h⟩
        cases k with
        | zero => exact .inl rfl
        | succ k => exact .inr (image qs 1 (sqIter x k))
      exact .inr ⟨.inl (hc later),i,hi,.inl h⟩
    exact .inr ⟨.inr (hf x (project_fraction pairs hi h)),i,hi,.inr h⟩
  · rintro (⟨i,hi,_,h⟩|⟨_,hit⟩)
    · exact ⟨i,by omega,.inl h⟩
    exact hit

private theorem prime_window {ps : List ℕ}
    (hd : 0 < d) (co : ps.Pairwise Nat.Coprime)
    (test : ∀ p ∈ ps, Nat.Prime p ∧ p-1 ∣ 2^a * (2^d-1)) :
    Wrap ps.prod a d := by
  apply (wrap_parts_iff hd co (fun p hp => Or.inl (test p hp).1)).mpr
  rw [Finset.lcm_dvd_iff]
  intro p h
  obtain ⟨hp,dv⟩ := test p (List.mem_toFinset.mp h)
  rwa [Nat.totient_prime hp]

/-- The three coprime panels in the E3 program. Each equality holds
for every residue, including nonunits and zero. -/
theorem windows :
    Wrap [31,127,1597,3331,4219,11971].prod 2 36 ∧
    Wrap [31,181,1597,3331,4219,11971].prod 2 36 ∧
    Wrap [31,127,2731,3121,3361,8737].prod 5 12 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply prime_window (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> norm_num

#print axioms filtered_scan_iff
#print axioms windows
end ThreeFours.QDomain.Depth.Panel
