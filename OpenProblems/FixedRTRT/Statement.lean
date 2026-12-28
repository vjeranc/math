import Math.Forests.Lifts
import Math.Forests.AOrbit

/-! # The open classification of ordered forests fixed by RTRT -/

namespace OpenProblems.FixedRTRT

open Forests Forests.Tree

/-- Every solution is a symmetric lift of one of the eight listed primitive
representatives, including the empty forest. Each such lift is a solution. -/
def Statement : Prop :=
  ∀ f : Forest, FixedRTRT f ↔ ∃ p ∈ knownPrimFixedM2Trees, IsLift p f

/-- The proposed complete set of return times of the A-orbit. -/
def ReturnTimes : Prop :=
  ∀ k : ℕ, rList (A k) = A k ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4

end OpenProblems.FixedRTRT
