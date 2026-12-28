# Math

Lean proofs by @vjeranc with Codex. Each guide states the rules, points to the main theorems and explains how the proof fits together.

## Results

| Proof guide | What Lean proves |
|---|---|
| [Knuth’s conjecture from 4 and 3](Math/Knuth/README.md) | Square root, floor and factorial reach every positive integer from 4. With integer square root and factorial, a natural starting value works exactly when it is at least 3. |
| [Relaxed Collatz and OEIS variants](Math/Collatz/README.md) | Allowing 3x+1 at every input lets every positive integer reach 1. The proof covers A125731 and the related inverse rules A109732 and A261414. The A166549 count assumes termination of the ordinary path. |
| [Three fours](Math/ThreeFours/README.md) | Infinitely many positive integers have no three-four expression, even with arbitrary real intermediate values. The proof gives an explicit family. |
| [Why 91 needs four fours](Math/NinetyOne/README.md) | The minimum for 91 is four. Every other positive integer through 100 has an expression with exactly three fours. |
| [The digit set {3, 4, 5, 7, 8}](Math/Digits/README.md) | In the natural-number grammar, this is the unique smallest alphabet preserving **every** ten-digit minimum. A shortest expression for 8,567 needs five distinct digits. |

The two digit problems use different operations. The [real four puzzle](Math/ThreeFours/README.md#rules) permits division, square roots and decimal notation. The [natural-number grammar](Math/Digits/README.md) uses addition, multiplication, exponentiation, factorial and derangement. The five-digit result concerns the **alphabet**, with repeated use allowed.

### Further results

- [Reducing three-four expressions](Math/ThreeTest/README.md) gives exact equivalences for arbitrary positive targets and a descending unary step above 100. Deciding every binary case remains open here.
- [Coverage and minimum costs](Math/FourBounds/README.md) gives bounds for whole intervals and a verified lookup table for 2,944 targets. The entries include 2,763 proofs of minimum three. The four-four witnesses for 101 and 113 establish upper bounds only.
- [Freely chosen decimal digits](Math/Decimal/README.md) proves that 284 needs three digits and gives an infinite arithmetic progression requiring at least three.

## Open problem

**[Fixed ordered forests (fixed-rtrt)](fixed-rtrt/STATUS.md)** asks which forests satisfy RTRT(f) = f. The classification of primitive trees is conditional on `NoReturn`. The directory preserves the original sources and Git history as a separate Lean project.

## Library

The [shared library](Math/Shared/README.md) covers [graded expression trees](Math/Shared/Graded.lean), [halfway tests](Math/Shared/Trees/README.md), [natural-expression costs](Math/Shared/NaturalExpressions/README.md), [real expressions](Math/Shared/RealFours.lean), derangements, factorial ratios and the [signed Collatz certificate](Math/Shared/CollatzStaircase.lean).

Import [`Math`](Math.lean) for the complete library, or import a topic alone.

```lean
import Math.NinetyOne

#check ThreeFours.NinetyOne.cost
#check ThreeFours.NinetyOne.first_hundred_iff
```

## Checking the proofs

Use Elan, Git, Bash, curl, zstd, sha256sum and a C toolchain. The root project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lake-manifest.json). From the repository root, run

```sh
./check.sh
```

This gets the Mathlib cache on a fresh checkout, prepares the external proof described below, builds `Math` and runs the [axiom audit](scripts/Audit.lean). The audit checks every theorem in the imported `Math` modules and accepts only `propext`, `Classical.choice` and `Quot.sound`. The first run downloads large files and checks several lengthy finite certificates. On a machine with limited RAM, use `LEAN_NUM_THREADS=1 ./check.sh` to reduce parallel work.

For the additional forest project, run `./check.sh --with-forest`. It uses Lean 4.28.0 and includes `native_decide` checks. It is outside the root library and its axiom audit.

### Checking selected results

The following targets work independently of the external proof.

```sh
lake exe cache get
lake build Math.Knuth
lake build Math.Collatz
lake build Math.Digits
```

For the real-valued results, run `./scripts/schanuel.sh` after obtaining the Mathlib cache, then build a topic such as `lake build Math.NinetyOne`.

### Transcendence dependency

The real-valued arguments use [Schanuel’s theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) to control powers with irrational exponents. The [setup script](scripts/schanuel.sh) downloads the [proof export hosted at MIT](https://math.mit.edu/~drew/schanuel/), checks the SHA-256 of the decompressed data and runs [ReplaySchanuel](ReplaySchanuel.lean). Lean’s kernel checks the additional declarations against the pinned Mathlib environment. The resulting `VerifiedSchanuel` module is cached locally under `.lake/`. The Git repository contains the replay source and digest.

## Attribution

The [Knuth](Math/Knuth/README.md#sources-and-acknowledgments) and [Collatz](Math/Collatz/README.md) guides credit the original statements, proofs and discussions. Adapted Left to Solve sources retain the upstream [Apache 2.0 license](Math/Collatz/LICENSE) and [notice](Math/Collatz/NOTICE). The forest project keeps its original [GPL-3.0-only license](fixed-rtrt/LICENSE).
