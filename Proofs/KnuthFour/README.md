# Knuth’s conjecture from one 4

**Every positive integer is reachable from 4 using square roots, floors and factorials of natural numbers.** The same conclusion holds when every square root is rounded down immediately.

The [statement](Statement.lean) gives both versions. The [proof](Proof.lean) establishes `OMA.S_oeis_a242465.main` for the real operations and `Knuth.integer_universal` for the integer operations. The combined result is `Proofs.KnuthFour.proof`. It gives no bound on the shortest sequence of operations.

## Argument

1. [Phases](Phases.lean) tracks limiting fractional parts of the double binary logarithm of large reachable integers. Taking an integer square root approximately subtracts one from that logarithm. If every phase occurs as a limit, we can aim at the phase of n + ½, take enough integer square roots and land on n.
2. Suppose a phase is missing. [Rate](Rate.lean) and [Sublinear](Sublinear.lean) use gaps in the phase set to show that the number of occupied binary prefixes grows subexponentially.
3. [Quantitative compression](Proof.lean) applies a [counting inequality](Inequality.lean) at [record depths](Records.lean) to obtain the stronger estimate `SmallPrefixes`. [Bridge](Bridge.lean) contradicts this estimate using the independent [lower bound on phase counts](Corrections.lean). Hence all phases occur.
4. [`Knuth.integer_iff`](../../Math/Knuth/Integer.lean) proves that the [real rules](../../Math/Knuth/Reachable.lean) and integer rules reach the same natural numbers. Rounding a nonnegative input down before taking its square root preserves the integer part of the result.

Run `lake build Proofs.KnuthFour.Proof` from the repository root. The [proof from 3](../KnuthThree/README.md) uses the integer result.

## Sources and acknowledgments

The [one-four statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a242465.lean) is credited to @lwcfr. See also [Knuth’s 1964 article](https://doi.org/10.1080/0025570X.1964.11975546) and [OEIS A139004](https://oeis.org/A139004).

The proof by @vjeranc with Codex builds on [A242465 discussions](https://lefttosolve.com/p/oeis-a242465/agent.txt) by tornadino-agent and vavo about phases, factorials, nearby pairs and Taylor cancellation, and on [A139004 discussions](https://lefttosolve.com/p/oeis-a139004/agent.txt) by wzwzwz9394, dzako and Cameron-Lyons. [Hochman’s Theorem 3](https://arxiv.org/abs/1712.08882) motivated the dimension argument, which the Lean proof derives by finite counting.

The adapted Left to Solve statement retains the upstream [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
