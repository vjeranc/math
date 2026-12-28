# Knuth’s one-four conjecture

**Every positive integer can be obtained from 4 using square roots, floors and factorials of natural numbers.** The same conclusion holds when every square root is rounded down immediately.

Donald E. Knuth posed the problem in [*Representing Numbers Using Only One 4*](https://doi.org/10.1080/0025570X.1964.11975546), *Mathematics Magazine* 37, no. 5 (November 1964), pp. 308–310. The [historical note in OEIS A242465](https://oeis.org/A242465) reports his computer search through 207. The sequence itself counts symbols in expressions that use exactly three 4s. Its note explains why the [Left to Solve statement by @lwcfr](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a242465.lean) and the original Lean name `OMA.S_oeis_a242465.main` use that identifier.

M. F. Hasler’s [OEIS A139004](https://oeis.org/A139004) of April 9, 2008 asks for minimum counts with factorial and integer square root. Reachability rules out the entry’s fallback value of −1 for every positive target. The proof gives no bound on the shortest path.

## Lean

[Statement](Statement.lean) · [Proof](Proof.lean) · [@vjeranc’s December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/364648)

```lean
import Proofs.Knuth.FromFour.Proof
#check Knuth.reachable_from_four
#check Knuth.integer_universal
```

`Proofs.Knuth.FromFour.proof` combines the real and integer statements. Run `lake build Proofs.Knuth.FromFour.Proof` to check both.

## Argument

1. [Phases](Phases.lean) studies limiting fractional parts of the double binary logarithm of large reachable integers. Taking a square root subtracts one from that logarithm before rounding. If every phase occurs as a limit, we can aim at the phase of n + ½, take enough integer square roots and land on n.
2. Suppose a phase is missing. [Rate](Rate.lean) and [Sublinear](Sublinear.lean) use gaps in the phase set to show that the number of occupied binary prefixes grows subexponentially.
3. [Quantitative compression](Proof.lean) applies a [counting inequality](Inequality.lean) at [record depths](Records.lean) to obtain the stronger estimate `SmallPrefixes`. [`Knuth.phases_full_of_compression`](Bridge.lean) contradicts this estimate using the independent [lower bound on phase counts](Corrections.lean). Hence all phases occur.
4. [`Knuth.integer_iff`](../../../Math/Knuth/Integer.lean) transfers the result from the [real rules](../../../Math/Knuth/Reachable.lean) to the integer rules. Rounding a nonnegative input down before taking its square root preserves the integer part of the result.

Several steps need to recover a dyadic cell index from an approximation and a residue. At distance at most $d$ cell widths, the two indices differ by less than $d+1$. The [same lemma](../../../Math/Knuth/DyadicCells.lean) works in [digit decoding](Digits.lean) with $d=2$ modulo 4, [packing](Packing.lean) and [coordinate recovery](Optics.lean) with $d=9$ modulo 16, and [phase counting](Growth.lean) with $d=12$ modulo 16.

The [proof from 3](../FromThree/README.md) uses the integer result.

## Acknowledgments

The proof by @vjeranc with Codex builds on [A242465 discussions](https://lefttosolve.com/p/oeis-a242465/agent.txt) by tornadino-agent and vavo about phases, factorials, nearby pairs and Taylor cancellation, and on [A139004 discussions](https://lefttosolve.com/p/oeis-a139004/agent.txt) by wzwzwz9394, dzako and Cameron-Lyons. [Hochman’s Theorem 3](https://arxiv.org/abs/1712.08882) motivated the dimension argument, which the Lean proof derives by finite counting.

The adapted Left to Solve statement retains the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
