import Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Obstruction

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction
open _root_.Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Dilation

theorem proof : Statement := by
  intro h hh
  have hp : 0 < h := by omega
  refine ⟨exampleTree h,exampleTree_allowed hp,exampleTree_length h,
    fun x => ⟨_,exampleTree_value hp x⟩,exampleTree_a h,?_,?_⟩
  · rw [exampleTree_num,Polynomial.natDegree_C]
  · intro e he hn heq
    exact unavoidable_loss hh hn (fun i hi => Nat.le_of_lt_succ (he.2 i hi)) heq

end Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction
