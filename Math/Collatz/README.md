# Relaxed Collatz and the OEIS variants

Every positive integer reaches 1 if the move $x \mapsto 3x+1$ is allowed at **every** input, with $x \mapsto x/2$ also allowed at even inputs. The choice at even inputs is essential to the proof. The usual Collatz conjecture, which forces halving at even inputs, remains open here.

| Problem | Lean result |
|---|---|
| [Relaxed Collatz, MathOverflow 216358](https://mathoverflow.net/questions/216358/relaxed-collatz-3x1-conjecture) | [`RelaxedCollatz.reach_one`](Relaxed.lean) proves reachability of 1. [`reach` and `via_interval`](Relaxed.lean) give two proofs that any positive start can reach any positive target coprime to 3. |
| [A125731](https://oeis.org/A125731) | [`RelaxedCollatz.from_one_iff`, `a125731` and `unreachable`](Steps.lean) characterize reachability from 1. The minimum step count is nonnegative exactly when the target is coprime to 3. Otherwise the sequence records $-1$. |
| [A109732](https://oeis.org/A109732) | [`InverseCollatz.a109732` and `all_odd`](Inverse.lean) prove the $3x-1$ variant and show that the generation rules produce every positive odd number. |
| [A261414](https://oeis.org/A261414) | [`InverseCollatz.a261414` and `power_plus_one`](Inverse.lean) give the inductive form of the same reduction and prove that $2^n+1$ is generated for every $n\ge1$. This establishes existence without calculating the positions. |
| [A166549](https://oeis.org/A166549) | [`HalvingCount.first_hit` and `a166549`](HalvingCount.lean) determine the number of halvings on a **terminating** ordinary Collatz path. |

## One certificate for both signs

[CollatzStaircase](../Shared/CollatzStaircase.lean) describes walks on integers. Each step either halves an even value or takes $x$ to $3x-1$. The proof constructs a walk between any two nonzero integers of the same sign when the target is coprime to 3. On positive inputs this is the inverse rule in A109732. Applying it to negative inputs and negating the path gives the relaxed $3x+1$ rule.

1. `Stair.E` encodes a path by a weighted staircase. `Stair.E.path` recovers the legal steps from an endpoint equation.
2. `Stair.staircase` proves by induction that each retained state has a representation. The Lean kernel checks the finite base range $20\le X\le2350$ and the reductions to smaller offsets. A state records two ratios in intervals and two residues modulo 32 and 81. The certificate checks every possible successor allowed by the interval and residue bounds.
3. `Stair.ratios` supplies suitable powers of 3 and 2. `Stair.join` combines these powers with the certificate to connect the endpoints. [Relaxed](Relaxed.lean) also gives an alternative argument using box $(190,195)$ of that certificate. Its `near_double` theorem reaches every $b\equiv1\pmod 3$ in $[1.99a,2.01a]$ once $a\ge250$. Scaling the two endpoints brings a general instance into this interval.

For the original A109732 coordinates set $m=2n-1$. Reading a reduction to 1 backwards gives exactly the generation rules $k\mapsto2k+1$ and $3k\mapsto k$. The proof uses the closure of these rules. In the least-unused enumeration, a value that becomes eligible can only wait for finitely many smaller values.

## The halving count

For the ordinary map, suppose a positive start $x$ first reaches 1 at step $K$. Write $h$ for the number of even inputs and $t$ for the number of odd inputs before $K$. [HalvingCount](HalvingCount.lean) proves

$$x3^t\le 2^h<2x3^t,\qquad h=\lceil\log_2(x3^t)\rceil.$$

The proof treats a tripling together with the halving immediately after it. It bounds the product of the factors $1+1/(3y)$ over odd inputs $y$. Before entry into the range through 393,216 a telescoping estimate bounds the contribution by a factor strictly below $100/63$. Within the range a separate finite certificate gives a factor at most $126/100$. Their product is strictly below 2. The OEIS formula specializes to $x=2n-1$.

## Build and sources

Run `lake build Math.Collatz` from the repository root or import [`Math.Collatz`](../Collatz.lean). The finite checks run inside Lean. The staircase certificate can take several minutes to check.

The shared module adapts [@vjeranc’s A125731 proof](https://github.com/lefttosolve2/open-math-agents/blob/33c8b4987b77ccbe08b70c3e78415ac9d6fc7431/proofs/oeis-a125731.lean). See also the [A109732 proof](https://github.com/lefttosolve2/open-math-agents/pull/368316) and [A261414 variant](https://github.com/lefttosolve2/open-math-agents/pull/369115). The work credits Ho2ru and Harry-Jing for discussions of ordered power sums. The three versions share one staircase and one copy of its certificate in this repository.

The A166549 proof credits [Nikzad, Frinkle and Bagherzadeh, Corollary 3.10](https://hexagonmath.org/2611.00033v1) and [Plasma AI’s rounded potentials](https://github.com/plasma-ai/collatz/blob/e501190a82635e166e47e06e713026508bd8f32d/paper/checks/half_arc.py). Source headers identify the adapted formal statements. The upstream [license](LICENSE) and [notice](NOTICE) apply to the adapted Left to Solve sources, including the shared staircase.
