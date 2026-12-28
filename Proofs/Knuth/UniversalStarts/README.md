# Universal starts for factorial and integer square root

**A natural number reaches every positive integer exactly when it is at least 3.** This classification combines [Knuth’s 1964 starting value of 4](https://doi.org/10.1080/0025570X.1964.11975546) with M. F. Hasler’s observation in [OEIS A139003](https://oeis.org/A139003) on April 9, 2008 that 3 is the smallest possible starting value.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Step relation](../../../Math/Knuth/Starts.lean)

```lean
import Proofs.Knuth.UniversalStarts.Proof
#check Knuth.universal_start_iff
```

**Necessity.** Both operations preserve the set {0, 1, 2}. No start in that set reaches 3.

**Sufficiency.** At any value at least 9, the integer square root is smaller and still at least 3. Repetition reaches the interval from 3 to 8. The [proof from 3](../FromThree/README.md) supplies paths to 4 from 3, 5 and 6. Starting at 7, one factorial and two integer square roots give 8. Starting at 8, one factorial and three integer square roots give 3. Thus every start in the interval reaches 4, and the [proof from 4](../FromFour/README.md) supplies the rest of the path.

Run `lake build Proofs.Knuth.UniversalStarts.Proof` to check `Proofs.Knuth.UniversalStarts.proof`. The original theorem `OMA.S_oeis_a139003.universal_iff` in [the December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/364913) extends [Sudharsan Rajendiran’s statement for 3](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean) to all starts. See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
