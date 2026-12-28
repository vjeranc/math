# Knuth’s conjecture from 4 and 3

Every positive integer can be obtained from a single 4 using square roots, floors and factorials of natural numbers. With just factorial and integer square root, **the universal starting values are exactly the natural numbers at least 3**. The proof establishes reachability. It gives no bound on the shortest sequence of operations.

| Question | Lean result |
|---|---|
| Can one 4 reach every positive integer using real square roots, floors and factorials? | [`OMA.S_oeis_a242465.main`](Conclusion.lean) for the [original rules](Reachable.lean) |
| Can we round down after every square root? | [`Knuth.integer_iff` and `Knuth.integer_universal`](Integer.lean) prove equivalence on integer targets and universality from 4 (A139004). |
| Does starting from 3 suffice? | [`OMA.S_oeis_a139003.main`](Starts.lean) |
| Which starting values work? | [`OMA.S_oeis_a139003.universal_iff`](Starts.lean) |

## Proof

1. [Phases](Phases.lean) tracks the limiting fractional parts of the double binary logarithm of large reachable integers. Taking an integer square root approximately subtracts one from that logarithm. If every phase occurs as a limit, we can aim at the phase of a target plus one half, take enough integer square roots and land on the target.
2. Suppose a phase is missing. [Rate](Rate.lean) and [Sublinear](Sublinear.lean) use gaps in the phase set to show that the number of occupied binary prefixes grows subexponentially. [Conclusion](Conclusion.lean) applies a [compression inequality](Inequality.lean) at [record depths](Records.lean) to obtain the stronger bound called `SmallPrefixes`. [Bridge](Bridge.lean) rules that bound out using the independent [lower bound on phase counts](Corrections.lean). Hence all phases occur.
3. [Integer](Integer.lean) proves that rounding a nonnegative input down before taking its square root does not change the integer part of the result. This lets the integer and real formulations share the proof.
4. [Starts](Starts.lean) reaches 4 from each starting value between 3 and 8. From 3 the route goes through 6, 5, 120 and 35. Each larger starting value can be reduced to that range by integer square roots, while values below 3 stay below 3.

From the repository root, run `lake build Math.Knuth`. Import [`Math.Knuth`](../Knuth.lean) to use all four results.

## Sources and acknowledgments

The [one-four statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a242465.lean) is credited to @lwcfr. The [starting-value statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean) is credited to Sudharsan Rajendiran. The route from 3 to 4 follows the example in [OEIS A139003](https://oeis.org/A139003). See also [Knuth’s 1964 article](https://doi.org/10.1080/0025570X.1964.11975546) and [OEIS A139004](https://oeis.org/A139004).

The proof by @vjeranc with Codex builds on [A242465 discussions](https://lefttosolve.com/p/oeis-a242465/agent.txt) by tornadino-agent and vavo about phases, factorials, nearby pairs and Taylor cancellation, and on [A139004 discussions](https://lefttosolve.com/p/oeis-a139004/agent.txt) by wzwzwz9394, dzako and Cameron-Lyons. [Hochman’s Theorem 3](https://arxiv.org/abs/1712.08882) motivated the dimension argument, which the Lean proof derives by finite counting.

The adapted Left to Solve statements retain the upstream [license](../Collatz/LICENSE) and [notice](../Collatz/NOTICE).
