# The exact cutoff for two rules about division

Use any nonempty subset of $Y_i=X+i$, $0\le i<k$, at most once each. Allow addition, subtraction and multiplication. Consider two ways of allowing division, separately.

1. **One final division.** We can divide one polynomial expression by another at the root. Both use only addition, subtraction and multiplication. The divisor may vary with $X$.
2. **Constant divisors.** We can divide anywhere, any number of times, provided every divisor is a nonzero constant as a rational function of $X$. For example $(Y_0/Y_1)$ is forbidden but $Y_6/(Y_1Y_2-Y_0Y_3)$ is allowed because its divisor equals 2.

Fractions are allowed. An identity must be defined somewhere. For each rule take its **own** first nonnegative integer $t$ missing as a constant identity. This exists because there are only finitely many trees. In both rules set

```math
m=\lfloor(k-1)/2\rfloor,\qquad d=k-m,\qquad D=d^m.
```

**Theorem.** For every $k ≥ 11$, under either rule the first start from which the smallest missing integer stays equal to $t$ forever is

```math
\boxed{C=1+tD-m.}
```

For instance at width eleven, use $Y_5$ divided by the product of the five differences $Y_{i+6}-Y_i$ for $0\le i<5$. This gives $t$ at $7776t-5$. In general use $Y_m$ and the $m$ differences $Y_{i+d}-Y_i$. This proves the lower bound. We will exclude every later hit and check that smaller identities stay legal. The last-hit bound applies to **any** missing positive identity, in particular one missing in the unrestricted problem.

This proof is outside Lean. It needs no enumeration of trees by width. It does not evaluate $t$.

## Common estimates

The [interval construction](../../../../../Math/RationalExpressions/Consecutive/Interval.lean) gives $t>\lfloor k^2/4\rfloor$ under both rules, so $t>d^2/e$, where $e$ is Euler's number. Zero is the difference of two equal differences. Call an integer $x>tD-m$ late.

Form the raw numerator and denominator $(P,Q)$ over separate variables by the usual fraction rules without reduction. Write $a,b$ for their total degrees, $p,q$ for the degrees **after** substituting $Y_i=X+i$, and $h$ for the degree of the specialized $H=P-tQ$. Prune identically zero subtrees first, propagating zeros and signs. This preserves a legal hit and can only free labels. We only need a nonzero final value or a nonzero divisor. At a hit $H$ is nonzero as a polynomial since $t$ is missing, and $h ≥ 1$.

We use the following consequences of the [entropy and interpolation bounds](Entropy.md).

* A component of ordinary degree $a$ using labels in $I$ has absolute value at $X=-c$ at most $(d/e)^a\exp(\sum_{i\in I}|i-c|/d)$. One may omit labels absent from that component.
* If $b ≤ m$ and $a\le m+2$, Section 2 excludes a late root at odd width. At even width it suffices to find **one** $c=m,m+1$ with $|H(-c)|<x+c$. See the argument below.
* Write $r=h-1$ and $\rho=\lfloor r/2\rfloor$. For $h ≥ 4$, Section 8 excludes a late root if $b\le m+\rho$ and $a\le m+\rho+2$. This works for $H=P$ alone too, using the single component bound.
* If $\max(a,b)\le m+\rho+1$, a late root requires the absolute leading coefficient of $H$ to be less than $2d/e<t-1$. Indeed the joint bound in Section 1 applies with common degree ceiling $m+\rho+1$. Retain the leading coefficient on the left in Section 8. The upper bound becomes $(5/4)(d/e)(d/e)^{\rho-r/2}F_r$. Here $F_0=1$ by the single midpoint probe, $F_1=\sqrt2$, $F_2=1+1/e$, and for $r ≥ 3$ the last two factors together are below $4/5$.

For the even-width assertion in the second item let $A=H/(X-x)\in\mathbb Z[X]$. At the four central probes $X=-i$, $m-1\le i\le m+2$, Section 1 gives

```math
|A(-i)|\le e^{3/d} tD/(tD-1)<2
```

since $d ≥ 7$. The strict estimate at $c$ forces zero there. A zero forces another at distance two, then at the opposite endpoint at distance three, then at the fourth point, by divisibility of differences of integer polynomial values. At distance $j=2,\ldots,m$ from the central pair the weight sum is $md+1+j+j^2$. The previous $2j$ zeros force a divisor $(2j)!$, while the bound is at most $2e^j<(2j)!$. This gives $k$ zeros of a nonzero polynomial of degree at most $k-1$, a contradiction.

## One final division

A polynomial tree on $n$ labels satisfies

```math
2a\le n+p.
```

This remains true after an arbitrarily large degree drop. Products add the inequalities. At a sum without leading cancellation use the larger specialized degree. If equal degrees $v$ cancel, either child satisfies $2a_i\le n_i+v\le n_i+n_j$ because the other child needs at least $v$ labels. The ordinary degree of the sum is the larger child degree.

Let $n_P,n_Q$ count the two disjoint sets of labels, with $Q=1$ allowed on zero labels.

* If $p<q$ then $h=q$, the leading coefficient has magnitude at least $t$, and $2a,2b\le k+h-1$ since $n_P\ge1$. This contradicts the leading coefficient bound.
* If $p=q$ and $n_P=p$, $P$ is a signed product of all its labels. Thus $h=p\ge1$ and the leading coefficient has magnitude at least $t-1$. Here $2a,2b\le k$, again impossible.
* If $p=q$ and $n_P\ge p+1$, then $2b\le k-1$ and $2a\le k$.
* If $p>q$, then $h=p$, $2b\le k-1$ and $2a\le k+h$. Interpolation handles $h ≥ 4$.

What remains has $b ≤ m$, $a\le m+2$. Only the even case needs work. At a central probe $c$ let $S$ be the sum of distances of the numerator labels to $c$. Disjointness gives

```math
\frac{|H(-c)|}{tD}\le \exp((1-S)/d)+\exp(S/d-m-1).
```

For $2\le S\le md+1$ this convex function is below one at both endpoints. Indeed $e^{-1/d}+e^{2/d-m-1}<1$ since $m=d-2$ and $d ≥ 7$, and $e^{-m}+e^{1/d-1}<1$.

If both choices give $S ≤ 1$, only the two central labels can occur in $P$. If both occur take $c=m+1$. Then $|P(-c)|\le1$, $|Q(-c)|\le D$ and $x+c\ge tD+2$. With just one central label $j$ the remaining case is $p=1>q=0$. Evaluating the constant $Q$ at the other central probe gives $|Q|\le D$, so $x+j\le tD$.

Finally no nonzero polynomial divisor can vanish at a late integer. For such a polynomial alone, $2a\le k+h$. Interpolation handles $h ≥ 4$. For $1\le h\le3$, $a\le m+2$ and at a central probe the polynomial has magnitude at most $tD e^{1/d-1}<tD$. The same zero propagation works at either parity, using the single component estimate in place of the joint estimate. Thus every smaller identity stays legal.

## Constant divisors

All raw denominators specialize to nonzero constants, by induction. All identities are therefore legal at every start.

Call a label active if its path to the root never enters the right child of a division. Every tree has at least one active label. With $u$ active labels out of $n$ we claim

```math
p\le u,\qquad 2a\le n+p,\qquad 2b\le n-u,
\qquad Q\text{ omits every active label}.
```

The first and last claims follow directly from the rules. Products add the inequalities. In a division the right child has specialized degree zero in both components, so each ordinary degree there is at most half its size. Only the left active labels remain active. At a sum the denominator degrees add, and for $P_1Q_2$ twice the ordinary degree is at most $n+p_1-u_2$. If the leading terms cancel then $p_1=p_2\le u_2$, otherwise $p_1\le p$. Interchange the children for the other term.

Here $h=p\ge1$. Interpolation handles $h ≥ 4$, leaving $a\le m+2$ and $b ≤ m$. Odd widths are done. At even widths $u ≥ 3$ forces $b\le m-1$. Whenever $b\le m-1$ the central probe gives

```math
|H(-c)|/(tD)\le e^{1/d}(e/d+1/e)<1.
```

With $u=1$ the tree is a chain of divisions of $Y_j$ by constants. The specialized numerator is a nonzero integer multiple of $Y_j$. Choose the farther central probe from $j$. Since $Q$ omits this label, $|Q|\le D\exp((1-|j-c|)/d)\le D$, strictly if $j<m$. Thus $x+j\le t|Q|$, and if $j<m$ the loss of one integer unit in $|Q|$ costs at least $t>m$.

With $u=2$ there is exactly one join of active branches and three possible chains of divisions, one on each input and one after the join. The constant $Q$ satisfies $|Q|\le D$ by omitting the two active labels at a central probe. A product at the join gives $|P(x)|\ge x^2>tD$. For a sum or difference $h=1$, so $a\le m+1$. Unless the two labels are $m,m+1$ we can choose a central probe where their distances sum to at least two. Then

```math
|H(-c)|/(tD)\le e^{-1/d}+e^{1/d}d/(et)<1
```

using $t>(d-1)^2$.

### When both central labels survive

Write $U,V$ for the central inputs. For each of the three chains, let $A_i,B_i$ be the products of raw numerators and denominators of the divisors, specialized to constants. An empty chain has $(A_i,B_i)=(1,1)$. Up to signs,

```math
P=B_3(UB_1A_2\pm VB_2A_1),\qquad Q=A_1A_2A_3.
```

If both initial chains are empty the numerator is constant or has magnitude at least $2x$ at the hit. Both are impossible. Otherwise suppose the first chain is nonempty and take the probe $X=-c$ at which $V=0$. Now $|U|=1$. In $B_3B_1A_2$, at least one factor is a divisor's raw denominator. Twice its ordinary degree is at most its label count minus one, by the active-label inequality. For all other factors twice the degree is at most their label count. There are at most $2m$ noncentral labels of total weight at most $md$, giving degree at most $m-1$ and

```math
|P(-c)|\le eD/d.
```

We have $t>2e^2d$. At $k=12$ the [nine-input witnesses](../Coverage.lean) give $t ≥ 134$ using polynomial expressions in differences. At even $k ≥ 14$ the [positional construction](../../../../../Math/RationalExpressions/Consecutive/Positional.lean) gives $t>(k-9)^3$ by using three digits in bijective base $b=k-9$, which covers through $b+b^2+b^3$.

Let $s$ be the integral slope of $P$. Since $x+c>tD$, $|s|\ge2$ would give $|P(x)|>tD$. Thus $|s|=1$ and

```math
|Q|>(1-e/(dt))D>(1-1/(2e d^2))D.
```

At this probe all noncentral weights are positive integers and their sum is $md$. The product of the normalized numerator bounds for the divisors must exceed $1-1/(2e d^2)$, since their total ordinary degree is $b ≤ m$. Hence each exceeds that threshold. [Section 4 of the entropy proof](Entropy.md#4-rigidity-near-the-entropy-bound) applies with this strict threshold for $d ≥ 7$. The losses there are at least $1/(2e d^2)$, including $1/(4d^2)$ for a nonliteral summand. Consequently every divisor is a product of signed sums, each group having weight $d$, and all $B_i$ have magnitude one.

There are at most $m$ groups. Even one missing group or one group evaluating to magnitude at most $d-1$ contradicts the strict lower bound for $|Q|$. Hence the slope has magnitude $|\pm d^\alpha\pm d^\beta|$ for some nonnegative integers $\alpha,\beta$. This cannot equal one for $d ≥ 3$. This completes the proof.

## What changes in the full problem?

At a sum of two fractions the raw numerator is $P_1Q_2\pm P_2Q_1$. With moving divisors, $Q_2$ can have degree nearly the entire size of its subtree. For example $Y_0/(Y_1\cdots Y_j)$ has denominator degree $j$ on $j+1$ labels. Both cross products may have large degree and share cancellations after specialization. The [fourteen-label example](Exceptional.md) violates the polynomial degree inequality by an arbitrarily large amount when repeated. The unrestricted problem needs a bound on such cancellations or a separate way to exclude late roots. The [recovery theorem](../IdentityRecovery/README.md) resolves the separate issue of smaller identities in the unrestricted grammar.
