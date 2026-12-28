import Math.Shared.NaturalExpressions.Alphabet
/-! An exact global support formula in the natural subgrammar. -/
namespace ThreeFours.Quotient.Simple
set_option autoImplicit false
set_option maxHeartbeats 2600000
def Lit (n k : ℕ) := (n=4 ∧ k=1) ∨ (n=44 ∧ k=2) ∨ (n=444 ∧ k=3)
def InS (n : ℕ) := ∃ a b : ℕ, 0 < a+b ∧ n=4*a+9*b
variable {x y k n : ℕ}

theorem big (h : 24 ≤ n) : InS n := by
  refine ⟨n/4-2*(n%4),n%4,?_,?_⟩ <;> omega
theorem small (h : InS n) : 4 ≤ n := by
  obtain ⟨a,b,u,e⟩ := h
  omega
theorem scale (h : InS x) (g : 0 < y) : InS (x*y) := by
  obtain ⟨a,b,p,rfl⟩ := h
  refine ⟨a*y,b*y,?_,by ring⟩
  rw [← add_mul]
  exact Nat.mul_pos p g

theorem necessary (e : Tree Lit k) : InS (run id e) := by
  have h : IsLeast (Letters.Lit Lit) 4 := by
    refine ⟨⟨1, .inl ⟨rfl,rfl⟩⟩, ?_⟩
    rintro a ⟨i,hi⟩
    unfold Lit at hi
    omega
  have hm : ∀ a ∈ Letters.Lit Lit, 4 ∣ a := by
    rintro a ⟨i,hi⟩
    unfold Lit at hi
    omega
  obtain ⟨hp,hc⟩ := (Letters.multiples h le_rfl hm _).mp ⟨k,e,rfl⟩
  rw [show numDerangements 4 = 9 by decide,AddSubmonoid.mem_closure_pair] at hc
  obtain ⟨a,b,he⟩ := hc
  simp only [smul_eq_mul] at he
  exact ⟨a,b,by omega,by omega⟩

def four : Tree Lit 1 := .atom 4 1 (.inl ⟨rfl,rfl⟩)
def nine : Tree Lit 1 := .der four

theorem make (a b : ℕ) (h : 0 < a+b) :
    ∃ e : Tree Lit (a+b), run id e = 4*a+9*b := by
  induction b with
  | zero =>
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases z : a=0
      · subst a; exact ⟨four,rfl⟩
      obtain ⟨e,g⟩ := ih (by omega)
      let w := Tree.add e four
      refine ⟨w,?_⟩
      change run id e + 4 = _
      omega
  | succ b ih =>
    by_cases z : a+b=0
    · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
      exact ⟨nine,by decide +kernel⟩
    obtain ⟨e,g⟩ := ih (by omega)
    let w := Tree.add e nine
    refine ⟨w,?_⟩
    change run id e + 9 = _
    omega

theorem support (n : ℕ) : (∃ k, k ∈ costs Lit id n) ↔ InS n := by
  constructor
  · rintro ⟨k,e,rfl⟩
    exact necessary e
  rintro ⟨a,b,h,rfl⟩
  exact ⟨a+b,make a b h⟩

theorem missing (n : ℕ) : (¬∃ k, k ∈ costs Lit id n) ↔
    n ∈ [0,1,2,3,5,6,7,10,11,14,15,19,23] := by
  rw [support]
  by_cases h : 24 ≤ n
  · simp [big h]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro hn
    by_contra v
    apply hn
    exact ⟨n/4-2*(n%4),n%4,by omega,by omega⟩
  rintro v ⟨a,b,h,g⟩
  omega

end ThreeFours.Quotient.Simple
