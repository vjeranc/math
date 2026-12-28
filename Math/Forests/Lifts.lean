import Math.Forests.Fixed
import Math.Forests.Mirror

/-!
# Lifting a primitive representative

An expansion must retain symmetry in both orientations. The representative
itself is always a witness when it is primitive and fixed.
-/

namespace Forests.Tree

def IsLift (p : Tree) (f : List Tree) : Prop :=
  node (primList f) = p ∧ Mirror f ∧ Mirror (tList f)

theorem isLift_iff (p : Tree) (f : List Tree) :
    IsLift p f ↔ node (primList f) = p ∧ FixedRTRT f := by
  rw [IsLift, mirror_iff, mirror_iff, fixed_iff_symmetries, SymmetricPair]

theorem realized_iff (p : Tree) :
    (∃ f, FixedRTRT f ∧ node (primList f) = p) ↔ PrimFixedM2 p := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact fixed_prim hf
  · cases p with
    | node f =>
      rintro ⟨hp, hm⟩
      exact ⟨f, (fixed_iff_m2 f).mpr hm, hp⟩

/-- A list or family of representatives covers all fixed forests exactly
when it contains every primitive fixed tree. -/
theorem lifts_iff (P : Tree → Prop) :
    (∀ f, FixedRTRT f ↔ ∃ p, P p ∧ IsLift p f) ↔ ∀ p, PrimFixedM2 p → P p := by
  constructor
  · intro h p hp
    obtain ⟨f, hf, rfl⟩ := (realized_iff p).mpr hp
    obtain ⟨q, hq, hl⟩ := (h f).mp hf
    exact (isLift_iff q f |>.mp hl).1.symm ▸ hq
  · intro h f
    constructor
    · intro hf
      exact ⟨_, h _ (fixed_prim hf), (isLift_iff _ _).mpr ⟨rfl, hf⟩⟩
    · rintro ⟨p, _, hp⟩
      exact ((isLift_iff p f).mp hp).2

/-- Inserting one extra leaf preserves the reduced shape but breaks reflection. -/
theorem asymmetric_expansion :
    ∃ f, node (primList f) = orbit5a ∧ ¬ FixedRTRT f := by
  refine ⟨[leaf, leaf, orbit2a, leaf], ?_, ?_⟩
  · simp [orbit2a, orbit5a, leaf, squeezeOuter, squeezeMid, contractRoot]
  · intro hf
    have := ((fixed_iff_symmetries _).mp hf).1
    simp [orbit2a, leaf, rList] at this

end Forests.Tree
