# How much length does the Dyck condition cost?

For a positive integer $n>1$, let $L(n)$ be the minimum number of relaxed Collatz steps to 1. Let $D(n)$ impose the strict rational Dyck condition with both move counts positive, and let $D_c(n)$ also require the counts to be coprime. A halving counts as one step, as does a triple step.

**Open here.** Is $D(n)/L(n)$ bounded over all $n>1$? What about $D_c(n)/L(n)$? The [existence proof](README.md) shows that the numerators are finite. Its use of density gives no constant factor.

## A sharp finite bound

For every $2\le n\le 2^{20}$, the verified inequalities are

```math
L(n)\le D(n)\le D_c(n)\le 17\lceil\log_2 n\rceil\le17 L(n).
```

No single move reduces a value by more than a factor of 2. Thus it suffices to check a single witness per start against the bit length of $n-1$. This avoids any assumption that the search returns a shortest path.

Equality of the two ratios with 17 occurs at $n=2$. The unrestricted word is $D$. Any path with both moves that stays above the diagonal starts with $U$, taking 2 to 7. A breadth-first search excludes length below 17 with that first move. The word `UUDUDUDDUDDDUDDDD` attains 17 with counts 6 and 11. The convention requiring both moves matters for powers of two.

To reproduce the finite check in this directory, compile the [search](scripts/witnesses.cpp) and stream the words into the independent [verifier](scripts/check.py).

```bash
set -o pipefail
g++ -std=c++20 -O3 scripts/witnesses.cpp -o /tmp/collatz-dyck-witnesses
/tmp/collatz-dyck-witnesses | python3 scripts/check.py
```

Both programs accept the same optional upper limit for a smaller test. The search joins a forward prefix to a precomputed suffix. The largest ratio of halvings to triples among nonempty prefixes of the first part must lie below the final ratio. The smallest ratio over nonempty suffixes of the second part must lie above it. This follows by subtracting the prefix counts from the total counts. The search prunes states and is incomplete. The verifier checks every step, exact divisibility, coprimality, the diagonal inequalities, the endpoint, the length, and that every input appears exactly once in order. It also checks the lower bound at 2. These finite checks are separate from Lean.

## Why the current sufficient condition cannot prove the general bound

Let $S(n)$ be the shortest length subject to the additional small-weight condition used by the [Lean construction](Proof.lean). **The ratio $S(n)/L(n)$ is unbounded.** The proof below uses counting and applies even if coprimality is dropped.

For an endpoint of 1, any word with $a$ triples and $b$ halvings has doubled weight

```math
z=2^{b+1}+1-3^a(2n+1).
```

The construction ensures $0<3z<\min(3^a,2^b)$. For fixed $a,b$, increasing $n$ by one decreases $z$ by $2\cdot3^a$, more than the entire allowed interval. Thus each pair can serve at most one start. There are at most $(m+1)^2$ possible starts with $S(n)\le m$.

Now start at $y=1$ and repeat the following inverse step $t$ times. At any positive $y$ coprime to 3, choose $j\in\lbrace 1,\ldots,6\rbrace$ such that $2^j y\equiv4$ or $7\bmod 9$, and replace $y$ by $(2^j y-1)/3$. There are exactly two choices because 2 generates the six units modulo 9. Both yield odd positive integers coprime to 3. Each step reverses a word $UD^j$ of length at most 7. Given the resulting integer $x$, the last choice is recoverable as $j=\nu_2(3x+1)$ since the prior $y$ was odd. Different choice strings of the same length therefore yield distinct starts.

We obtain at least $2^t-1$ starts greater than 1 with $L(n)\le 7t$. If $S(n)\le C L(n)$ for all these starts then

```math
2^t-1\le(\lfloor 7Ct\rfloor+1)^2,
```

which fails for large $t$. This argument limits the sufficient condition. Arbitrary strict Dyck words can have much larger weight. The counting argument is a mathematical deduction, separate from the formalization.

## Variable endpoints

A bound uniform over arbitrary pairs of endpoints fails even without the weight condition. Use $2y\to y$ for arbitrarily large $y$ coprime to 3. The unrestricted length is 1. Each fixed word with $a>0$ triples and $b$ halvings acts as $(3^a x+c)/2^b$ with $c>0$. At $x=2y$ it can equal $y$ for at most one value of $y$. Only finitely many words have bounded length. This leaves the fixed target 1 question intact.
