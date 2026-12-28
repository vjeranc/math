# Math

Lean proofs by @vjeranc with Codex. The [mathematical library](Math/README.md) contains reusable objects and lemmas. Each result in [Proofs](Proofs/) has its own statement, proof and guide. The [classification of fixed ordered forests](OpenProblems/FixedRTRT/README.md) remains open.

## Proof index

### Knuth’s conjecture

| Guide | Result |
|---|---|
| [From 4](Proofs/KnuthFour/README.md) | Every positive integer is reachable by square root, floor and factorial. The integer-square-root formulation is equivalent. |
| [From 3](Proofs/KnuthThree/README.md) | A path from 3 to 4 gives universality from 3. |
| [Universal starting values](Proofs/KnuthUniversal/README.md) | With factorial and integer square root, a natural starting value works exactly when it is at least 3. |

### Collatz and related sequences

| Guide | Result |
|---|---|
| [Relaxed Collatz](Proofs/RelaxedCollatz/README.md) | Allowing 3x+1 at every input and halving at even inputs lets every positive integer reach 1. |
| [A125731](Proofs/A125731/README.md) | Reachability from 1 and the sign of the minimum step count |
| [A109732](Proofs/A109732/README.md) | The inverse rules generate every positive odd number. |
| [A261414](Proofs/A261414/README.md) | Generation of every 2ⁿ + 1 for n ≥ 1 |
| [A166549](Proofs/A166549/README.md) | The halving count along an ordinary Collatz path **assuming it reaches 1** |

### Real four puzzle

[The rules](Math/Shared/RealFours.lean) permit real intermediate values, decimal notation, signs, square roots, factorial, derangement, arithmetic and powers. No bound is placed on the depth of unary operations.

| Guide | Result |
|---|---|
| [Three fours are insufficient](Proofs/ThreeFoursNonUniversal/README.md) | An explicit infinite family of missing positive integers |
| [Minimum for 91](Proofs/NinetyOne/README.md) | Exactly four fours are necessary and sufficient. |
| [First hundred](Proofs/FirstHundred/README.md) | 91 is the first positive gap and the only one through 100. |
| [Arbitrary targets](Proofs/ThreeFoursReduction/README.md) | Exact reductions for three fours. The binary cases still prevent a general decision procedure here. |
| [Minimum table](Proofs/MinimumTable/README.md) | 2,944 certified minima, including 2,763 targets of minimum three |
| [Coverage bounds](Proofs/FourCoverage/README.md) | Guaranteed coverage of growing intervals. The four-four witnesses for 101 and 113 give upper bounds only. |
| [Limits of finite summaries](Proofs/FourStateLimits/README.md) | Which information about a target is insufficient to determine its minimum |
| [Freely chosen digits](Proofs/ThreeDigits284/README.md) | 284 requires three digits, and an infinite progression requires at least three. |

### Natural expressions and digit sets

[The natural grammar](Math/Digits/README.md) uses addition, multiplication, exponentiation, factorial and derangement. An alphabet specifies which digits can be repeated.

| Guide | Result |
|---|---|
| [Minimal alphabet {3, 4, 5, 7, 8}](Proofs/MinimalAlphabet34578/README.md) | The unique smallest digit set preserving every minimum from the full alphabet |
| [Digit coverage](Proofs/DigitCoverage/README.md) | Exactly which alphabets reach every natural number |
| [Five distinct digits for 8,567](Proofs/FiveDigits8567/README.md) | Every shortest expression needs all five digit classes. |
| [91 across grammars](Proofs/NinetyOneGrammars/README.md) | The minimum is three with the five-digit alphabet, four in the real four puzzle and six with only 4 in the natural grammar. |
| [Literal prices for 91](Proofs/LiteralPrices91/README.md) | Exact cost for every pair of nonnegative prices of 4 and 7 |
| [The target x² + y](Proofs/Parabola/README.md) | When two literals suffice under the small-target hypothesis |
| [Sums of squares](Proofs/SumsOfSquares/README.md) | A078137 and reachability with the literals 4, 44 and 444 |

## Open problems

**[Fixed ordered forests](OpenProblems/FixedRTRT/README.md)** asks which forests satisfy RTRT(f) = f. The [reduction](OpenProblems/FixedRTRT/Proof.lean) proves that the proposed eight primitive representatives cover every fixed forest exactly when the A-orbit returns to mirror symmetry only at 0, 1, 2 and 4. A later return would construct a new representative. Excluding such returns remains open.

## Using the library

- Import [`Math`](Math.lean) for the reusable library. It depends only on Lean and Mathlib.
- Import [`Proofs`](Proofs.lean) for the library and every completed result.
- Import [`OpenProblems`](OpenProblems.lean) for the open statements and their checked partial results.
- To use one result, import `Proofs.<Name>.Proof`. The corresponding `Statement.lean` can be loaded on its own.

```lean
import Proofs.MinimalAlphabet34578.Proof

#print Proofs.MinimalAlphabet34578.Statement
#check Proofs.MinimalAlphabet34578.proof
```

[The shared library guide](Math/Shared/README.md) covers expression trees, cost bounds and the mathematical objects used by multiple projects. In particular, [the comparison for 91](Proofs/NinetyOneGrammars/README.md) combines the real minimum, the alphabet classification and the literal price formula.

## Checking the proofs

Use Elan, Git, Bash, curl, zstd, sha256sum and a C toolchain. The root project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lake-manifest.json). From the repository root, run

```sh
./check.sh
```

The script gets the Mathlib cache, prepares the external proof, builds `Math`, `Proofs` and `OpenProblems`, and runs the [audit](scripts/Audit.lean). The audit checks completed and conditional proofs separately against their advertised statements. It enforces the dependency boundary and permits only `propext`, `Classical.choice` and `Quot.sound` as theorem dependencies. The first run downloads large files and checks lengthy finite certificates. For limited RAM, use `LEAN_NUM_THREADS=1 ./check.sh`.

### Checking selected results

The library and individual statements need only the Mathlib cache. For example, the following commands also check three complete proofs without the external export.

```sh
lake exe cache get
lake build Math
lake build Proofs.NinetyOne.Statement
lake build OpenProblems.FixedRTRT.Proof
lake build Proofs.KnuthThree.Proof Proofs.RelaxedCollatz.Proof Proofs.MinimalAlphabet34578.Proof
```

For proofs that require the transcendence result, run `./scripts/schanuel.sh` after obtaining the cache. Then use `lake build Proofs.NinetyOne.Proof` or the corresponding target for the result of interest.

### Transcendence dependency

The real-valued arguments use [Schanuel’s theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) to control powers with irrational exponents. The source is OpenAI’s `openai/math` at commit `0a7d702ba75d`. The [setup script](scripts/schanuel.sh) downloads `Schanuel.solution.ndjson.zst` from [Andrew Sutherland’s verification archive at MIT](https://math.mit.edu/~drew/schanuel/), checks the SHA-256 of the decompressed data and runs [ReplaySchanuel](ReplaySchanuel.lean). Lean’s kernel checks the additional declarations against the pinned Mathlib environment. The resulting `VerifiedSchanuel` module is cached locally under `.lake/`.

For example, the [proof for 91](Proofs/NinetyOne/Reduction91.lean) supplies `OAI.NumberTheory.Transcendence.schanuel` to lemmas in the shared library. The [audit](scripts/Audit.lean) checks the imported theorem’s axiom dependencies directly. After setup, inspect it in Lean with

```lean
import VerifiedSchanuel

#check OAI.NumberTheory.Transcendence.schanuel
#print axioms OAI.NumberTheory.Transcendence.schanuel
```

## Attribution

The [Knuth](Math/Knuth/README.md) and [Collatz](Math/Collatz/README.md) guides credit the original statements, proofs and discussions. Adapted Left to Solve sources retain the upstream [Apache 2.0 license](Math/Collatz/LICENSE) and [notice](Math/Collatz/NOTICE). The [forest library](Math/Forests/README.md) and its open problem retain the original [GPL-3.0-only license](OpenProblems/FixedRTRT/LICENSE).
