# Math

Lean proofs by @vjeranc with Codex. The [mathematical library](Math/README.md) contains reusable objects and lemmas. Each result in [Proofs](Proofs/README.md) has its own statement, proof and guide. The [classification of fixed ordered forests](OpenProblems/FixedRTRT/README.md) remains open.

The [export index](Exports/README.md) lists which theorems use Schanuel and how to reproduce the import. [Three and four fours in print](Math/ThreeFours/History.md) follows the puzzle from the nineteenth century to the questions studied here.

## Proof index

### [Knuth’s factorial and square root conjecture](Proofs/Knuth/README.md)

In [*Representing Numbers Using Only One 4*](https://doi.org/10.1080/0025570X.1964.11975546) (1964), Donald Knuth studied what can be reached from 4 using factorials, square roots and floors. The [Knuth library guide](Math/Knuth/README.md) explains the equivalent integer formulation.

| Guide | Result |
|---|---|
| [Starting with one 4](Proofs/Knuth/FromFour/README.md) | Every positive integer is reachable by square root, floor and factorial. The integer-square-root formulation is equivalent. |
| [Starting with one 3](Proofs/Knuth/FromThree/README.md) | A path from 3 to 4 gives universality from 3. |
| [Universal starting values](Proofs/Knuth/UniversalStarts/README.md) | With factorial and integer square root, a natural starting value works exactly when it is at least 3. |

### [Collatz and related sequences](Proofs/Collatz/README.md)

The [relaxed Collatz question](https://mathoverflow.net/questions/216358/relaxed-collatz-3x1-conjecture) allows $3x+1$ at even inputs too. The [library guide](Math/Collatz/README.md) connects it to the inverse rules and the OEIS sequences.

| Guide | Result |
|---|---|
| [Relaxed Collatz](Proofs/Collatz/RelaxedToOne/README.md) | Every positive integer has a path to 1 under the relaxed rules. |
| [Rational Dyck paths](Proofs/Collatz/RationalDyck/README.md) | Every positive start can reach every positive target coprime to 3 strictly above the diagonal, with arbitrarily large coprime step counts. |
| [Minimum relaxed steps from 1 · A125731](Proofs/Collatz/RelaxedFromOne/README.md) | From 1, exactly the positive targets coprime to 3 are reachable. |
| [Generation of odd integers · A109732](Proofs/Collatz/OddGeneration/README.md) | The inverse rules generate every positive odd number. |
| [Powers of two plus one · A261414](Proofs/Collatz/PowersOfTwoPlusOne/README.md) | Generation of every 2ⁿ + 1 for n ≥ 1 |
| [Halvings before reaching 1 · A166549](Proofs/Collatz/HalvingCount/README.md) | The halving count along an ordinary Collatz path **assuming it reaches 1** |

### [Arithmetic expressions](Proofs/Expressions/README.md)

[Comparing the rules for 91](Proofs/Expressions/CompareGrammars91/README.md) shows how a change of digits or operations changes the minimum. The target costs three occurrences with the five-digit alphabet, four with real operations on 4 and six with natural operations on 4.

#### [Rational intermediate values](Proofs/Expressions/Rational/README.md)

[Repeated inputs](Proofs/Expressions/Rational/RepeatedOperand/README.md) must all be used. With [consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/README.md) each number is available at most once.

| Question | Example inputs | Answer |
|---|---|---:|
| [A258097 · Count the distinct nonnegative integers](Proofs/Expressions/Rational/RepeatedOperand/CountIntegers/README.md) | 3, 3, 3 | 9 |
| [A182002 · First missing positive integer with n copies of n](Proofs/Expressions/Rational/RepeatedOperand/FirstGapWithN/README.md) | 2, 2 | 2 |
| [A066409 · First missing positive integer with n nines](Proofs/Expressions/Rational/RepeatedOperand/FirstGapWithNine/README.md) | 9, 9, 9 | 1 |
| [A143190 · First gap with four consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/FourInputs/README.md) | 15 through 18 | 5 |
| [A071110 · Five consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/FiveInputs/README.md) | 62 through 66 | 7 |
| [A060316 · Six consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/SixInputs/README.md) | 207 through 212 | 13 |
| [A143191 · Seven consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/SevenInputs/README.md) | 1,854 through 1,860 | 29 |
| [A143192 · Eight consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/EightInputs/README.md) | 8,373 through 8,380 | 67 |
| [A143193 · Nine consecutive inputs](Proofs/Expressions/Rational/ConsecutiveInputs/NineInputs/README.md) | 83,747 through 83,755 | 134 |

Lean proves exact recurrences for the repeated inputs. For consecutive inputs it proves [why the first gap eventually stops changing](Proofs/Expressions/Rational/ConsecutiveInputs/Stabilization/README.md) and proves the [exact last start with one varying input](Proofs/Expressions/Rational/ConsecutiveInputs/MatchedInputs/README.md). For every width from four onward, [all smaller targets stay available](Proofs/Expressions/Rational/ConsecutiveInputs/IdentityRecovery/README.md) from the proposed cutoff. Lean also proves a [divisibility test at many points](Proofs/Expressions/Rational/ConsecutiveInputs/PolynomialProbes/README.md) for arbitrarily nested fractions. A [twelve-input counterexample](Proofs/Expressions/Rational/ConsecutiveInputs/DegreeObstruction/README.md) shows which cancellations cannot be simplified away. For the six examples, Lean checks that every smaller number can always be made. A [separate polynomial check](Proofs/Expressions/Rational/ConsecutiveInputs/Stabilization/scripts/README.md) verifies that each of the six examples starts the permanent run of that answer.

#### [Three and four fours with real intermediate values](Proofs/Expressions/Real/README.md)

[Ball and Eckenstein’s 1912 construction](Math/ThreeFours/History.md#ball-and-eckensteins-construction) reached every positive integer through 100 except 91 using three fours. The [minimum proof](Proofs/Expressions/Real/MinimumFor91/README.md) excludes three fours for 91. With $D$ counting derangements, four suffice.

```math
\frac{4}{0.\overline{4}-0.4}+D(\sqrt{4})=90+1=91.
```

[The rules](Math/Shared/RealFours.lean) permit real intermediate values, decimal notation, signs, square roots, factorial, derangement, arithmetic and powers. No bound is placed on the depth of unary operations.

| Guide | Result |
|---|---|
| [Three fours are insufficient](Proofs/Expressions/Real/ThreeFoursGaps/README.md) | An explicit infinite family of missing positive integers |
| [Minimum for 91](Proofs/Expressions/Real/MinimumFor91/README.md) | Exactly four fours are necessary and sufficient. |
| [The first gap with three fours](Proofs/Expressions/Real/FirstGap91/README.md) | 91 is the first positive gap and the only one through 100. |
| [Reducing three-four expressions](Proofs/Expressions/Real/ThreeFoursReduction/README.md) | Exact reductions for three fours. The binary cases still prevent a general decision procedure here. |
| [Table of exact minima](Proofs/Expressions/Real/MinimumTable/README.md) | 2,944 certified minima, including 2,763 targets of minimum three |
| [Coverage bounds](Proofs/Expressions/Real/IntervalCoverage/README.md) | Guaranteed coverage of growing intervals. The four-four witnesses for 101 and 113 give upper bounds only. |
| [Limits of finite summaries](Proofs/Expressions/Real/FiniteSummaryLimits/README.md) | Which information about a target is insufficient to determine its minimum |
| [Three freely chosen digits for 284](Proofs/Expressions/Real/FreeDigits284/README.md) | 284 requires three digits, and an infinite progression requires at least three. |

#### [Natural expressions and digit sets](Proofs/Expressions/Natural/README.md)

[The natural grammar](Math/Digits/README.md) uses addition, multiplication, exponentiation, factorial and derangement. An alphabet specifies which digits can be repeated.

| Guide | Result |
|---|---|
| [Minimal alphabet {3, 4, 5, 7, 8}](Proofs/Expressions/Natural/MinimalAlphabet34578/README.md) | The unique smallest digit set preserving every minimum from the full alphabet |
| [Digit coverage](Proofs/Expressions/Natural/AlphabetCoverage/README.md) | Exactly which alphabets reach every natural number |
| [Five distinct digits for 8,567](Proofs/Expressions/Natural/FiveDistinctDigits8567/README.md) | Every shortest expression needs all five digit classes. |
| [Literal prices for 91](Proofs/Expressions/Natural/LiteralPrices91/README.md) | Exact cost for every pair of nonnegative prices of 4 and 7 |
| [The target x² + y](Proofs/Expressions/Natural/SquarePlusLiteral/README.md) | When two literals suffice under the small-target hypothesis |
| [Sums of squares](Proofs/Expressions/Natural/SumsOfSquares/README.md) | A078137 and reachability with the literals 4, 44 and 444 |

## Open problems

**[Fixed ordered forests](OpenProblems/FixedRTRT/README.md)** asks which forests satisfy RTRT(f) = f. The [reduction](OpenProblems/FixedRTRT/Proof.lean) proves that the proposed eight primitive representatives cover every fixed forest exactly when the A-orbit returns to mirror symmetry only at 0, 1, 2 and 4. A later return would construct a new representative. Excluding such returns remains open.

## Using the library

- Import [`Math`](Math.lean) for the reusable library. It depends only on Lean and Mathlib.
- Import [`Proofs`](Proofs.lean) for the library and every completed result.
- Import [`OpenProblems`](OpenProblems.lean) for the open statements and their checked partial results.
- Import a whole family with [`Proofs.Knuth`](Proofs/Knuth.lean), [`Proofs.Collatz`](Proofs/Collatz.lean) or [`Proofs.Expressions`](Proofs/Expressions.lean). The expression proofs also split into [`Natural`](Proofs/Expressions/Natural.lean), [`Rational`](Proofs/Expressions/Rational.lean) and [`Real`](Proofs/Expressions/Real.lean).
- For an individual result, follow its directory path and append `.Statement` for the statement alone or `.Proof` for the proof.

```lean
import Proofs.Expressions.Natural.MinimalAlphabet34578.Proof

#print Proofs.Expressions.Natural.MinimalAlphabet34578.Statement
#check Proofs.Expressions.Natural.MinimalAlphabet34578.proof
```

[The shared library guide](Math/Shared/README.md) covers expression trees, cost bounds and the mathematical objects used by multiple projects. In particular, [the comparison for 91](Proofs/Expressions/CompareGrammars91/README.md) combines the real minimum, the alphabet classification and the literal price formula.

## Checking the proofs

Use Elan, Git, Bash, curl, zstd, sha256sum and a C toolchain. The root project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lake-manifest.json). From the repository root, run

```sh
./check.sh
```

The script gets the Mathlib cache, prepares the external proof, builds `Math`, `Proofs` and `OpenProblems`, and runs the [audit](scripts/Audit.lean). The audit checks completed and conditional proofs separately against their advertised statements. It enforces the dependency boundary and permits only `propext`, `Classical.choice` and `Quot.sound` as theorem dependencies. The first run downloads large files and checks lengthy finite certificates. For limited RAM, use `LEAN_NUM_THREADS=1 ./check.sh`.

### Checking selected results

The library and individual statements need only the Mathlib cache. The Knuth, Collatz, natural-expression and rational-expression families also build in full without the external export.

```sh
lake exe cache get
lake build Math
lake build Proofs.Expressions.Real.MinimumFor91.Statement
lake build OpenProblems.FixedRTRT.Proof
lake build Proofs.Knuth Proofs.Collatz Proofs.Expressions.Natural Proofs.Expressions.Rational
```

For [proofs that require Schanuel](Exports/README.md), run `./Exports/Schanuel/prepare.sh` after obtaining the cache. Then use `lake build Proofs.Expressions.Real.MinimumFor91.Proof` or the corresponding target for the result of interest.

### External proof exports

The [export index](Exports/README.md) follows the dependencies of each public Lean theorem. Seven completed results use [complex Schanuel](Exports/Schanuel/README.md), including the lower bound for 91. The index distinguishes the single-power argument from the nested-power argument. The [dependency check](Exports/Usage.lean) runs with `./check.sh`.

## Attribution

The [Knuth](Math/Knuth/README.md) and [Collatz](Math/Collatz/README.md) guides credit the original statements, proofs and discussions. Adapted Left to Solve sources retain the upstream [Apache 2.0 license](Math/Collatz/LICENSE) and [notice](Math/Collatz/NOTICE). The [forest library](Math/Forests/README.md) and its open problem retain the original [GPL-3.0-only license](OpenProblems/FixedRTRT/LICENSE).
