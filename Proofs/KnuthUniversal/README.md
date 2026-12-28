# Which starting values reach every positive integer?

**Exactly the natural numbers at least 3.** Each [step](../../Math/Knuth/Starts.lean) applies factorial or integer square root. The [statement](Statement.lean) quantifies over all starting values and all positive targets. The [proof](Proof.lean) establishes `OMA.S_oeis_a139003.universal_iff` and `Proofs.KnuthUniversal.proof`.

For necessity, both operations preserve the set {0, 1, 2}. No start in that set reaches 3.

For sufficiency, any value at least 9 has a smaller integer square root that is still at least 3. Repetition reaches the interval from 3 to 8. The [proof from 3](../KnuthThree/README.md) supplies paths to 4 from 3, 5 and 6. Starting at 7, one factorial and two integer square roots give 8. Starting at 8, one factorial and three integer square roots give 3. Thus every start in the interval reaches 4, and the [proof from 4](../KnuthFour/README.md) supplies the rest of the path.

Run `lake build Proofs.KnuthUniversal.Proof` from the repository root.

The step relation follows Sudharsan Rajendiran’s [Left to Solve statement for A139003](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean). See the upstream [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
