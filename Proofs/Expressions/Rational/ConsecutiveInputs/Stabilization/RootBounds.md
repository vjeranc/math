# Bounding exceptional starts for every width

For example, at width 13 there are many ways to assemble a target equation from the 13 inputs. One test applies to all of them. If clearing denominators gives a nonzero polynomial of degree 6 or higher, its roots are too early to upset the proposed cutoff. The same test applies to forbidden divisions. The [stabilization proof](README.md) explains why both kinds of roots matter.

Fix $k ≥ 4$. Each input $X+i$, $0\le i<k$, is available at most once. Allow any nonempty subset and rational intermediates under addition, subtraction, multiplication and division. Let $t$ be the first missing nonnegative constant identity. In particular $t ≥ k$ by the single differences and the usual expression for zero.

Write $m=\lfloor(k-1)/2\rfloor$, $b=k-1-m$, $d=b+1$, and $D=d^m$. The permanent cutoff $C_k$ satisfies

```math
1+tD-m\ \le\ C_k\ \le
1+\left\lfloor \frac94 t(m+1)!(b-1)!\right\rfloor.
```

The lower bound uses parallel differences. The upper bound below needs no tree enumeration. It can use the smaller $m!b!$ in place of $(m+1)!(b-1)!$ for every even $k$ and for all $k ≥ 12$.

There is a stronger restriction on any possible counterexample to the sharp cutoff $1+tD-m$. **From width 13 onward every relevant polynomial of degree at least $\lfloor k/2\rfloor$ is already ruled out.** Low-degree cancellations are the remaining issue. These results are mathematical proofs outside Lean.

## A pointwise bound on a raw pair

Keep the raw numerator and denominator $(P,Q)$ over $\mathbb Z[X]$ without cancelling factors. For two inputs $(a,b),(c,d)$, the four rules use $(ad\pm bc,bd)$, $(ac,bd)$ and $(ad,bc)$. For legality, separately exclude the zeros of every divisor's raw numerator, including denominators required within subexpressions. Discard expressions with an identically zero guard. All pair components, individual guard factors and target polynomials $P-tQ$ have degree at most $k$.

Use the norm

```math
N(a,b)=\max\{|a|,\ |a|/2+|b|\}.
```

Each raw rule has output norm at most the product of the input norms. By homogeneity and the triangle inequality, take nonnegative inputs in the unit ball $a\le1,\ b\le1-a/2$, and likewise for $c,d$. The two output tests are separately linear in each input pair and increasing in its coordinates. It suffices to check $(0,1)$ and $(1,1/2)$ on each side. For the sum, for example, $ad+bc\le a+c-ac\le1$ and $(ad+bc)/2+bd\le(a/2+b)(c/2+d)\le1$. For the product and quotient the respective second tests are $ac/2+bd\le1$ and $ad/2+bc\le1$ by the same two endpoint checks.

At $X=-j$, $0\le j<k$, the norm of a leaf is $1$ at offset zero, $3/2$ at distance one and its distance otherwise. Missing leaves can only decrease the product bound. Since $|P-tQ|\le tN(P,Q)$ for $t ≥ 2$, each relevant polynomial $H$ satisfies

```math
|H(-j)|\le \frac94\,t\,j!(k-1-j)!.\qquad\text{(1)}
```

This also covers every smaller target, including 0 and 1, and all individual guard factors. At the two endpoints one may replace $9/4$ by $3/2$.

## An integer-root bound using consecutive probes

Let $H$ be nonzero with a positive integer root $x$. Inspect $j=m,m+1,m-1,m+2,m-2,\ldots$ within the window, stopping at the first nonzero $H(-j)$. Such a $j$ exists by the degree bound since $x$ is another root. If there are $r$ earlier probes they form a consecutive interval adjacent to $j$. Factoring the corresponding monic linear factors and $X-x$ in $\mathbb Z[X]$ gives

```math
(x+j)r!\le|H(-j)|.
```

It remains to bound $j!(k-1-j)!/r!$.

* For $k=2m+1$, the center contributes $(m!)^2$. At distance $s ≥ 1$ the first probe contributes $(m+s)!(m-s)!/(2s-1)!$ and the second is smaller. Successive first-probe ratios are $(m+s+1)/[(m-s)(2s)(2s+1)]\le1$ for $1\le s<m$. Thus the maximum is $(m+1)!(m-1)!$.
* For $k=2m+2$ the two central probes give $m!(m+1)!$. At distance $s$ from the central pair the first contributes $(m+1+s)!(m-s)!/(2s)!$. Successive ratios are $(m+s+2)/[(m-s)(2s+1)(2s+2)]\le1$ for $1\le s<m$. The initial ratio $(m+2)/(2m)$ is at most 1 for $m ≥ 2$. For $m=1$ the endpoint improvement in (1) suffices.
* For odd widths with $m ≥ 6$ improve the order to $m,m+2,m-1,m+1,m-2,\ldots$. The divisors from earlier probes for the second through fourth tests are now $2,3,2$. Since $(m+2)(m+1)\le2m(m-1)$ and $m+1\le 2m$, none exceeds the central bound. The remaining probes have the same divisors as before and are also below the central bound.

Apply this to $P-tQ$ for each tree and to all guard factors of trees giving the smaller constant identities. Past the resulting bound $t$ cannot occur and every smaller identity is legal. This proves the claimed upper bound.

## A degree-sensitive bound for positive real roots

Suppose $h=\deg H\ge1$ and $H(x)=0$ for real $x>0$. Put $n=k-1$, $r=h-1$ and $A(j)=H(-j)/(-j-x)$. This is a polynomial of degree $r$ with leading coefficient of absolute value at least one, since $H$ has nonzero integer leading coefficient. Then

```math
x\le\frac94 t\, B_k(h),\qquad
B_k(h)=(k-h)!\sqrt{\frac{k\binom{2k-h}{h-1}}{\binom{2k-2h}{k-h}}}.\qquad\text{(2)}
```

For the proof put $w_n(j)=1/[j!^2(n-j)!^2]$ on $0\le j\le n$ and zero otherwise. Then $Z_n=\sum_j w_n(j)=\binom{2n}n/(n!)^2$ by Vandermonde's identity. Write $\nabla f(j)=f(j)-f(j-1)$. There is a polynomial $p_{n,r}$ of degree $r$ such that

```math
w_n(j)p_{n,r}(j)=\nabla^r w_{n-r}(j),\qquad
\mathrm{lc}(p_{n,r})=(-1)^r L,\qquad
L=\frac{(2n-r+1)!}{(2n-2r+1)!}.
```

Indeed start with $p_{n,0}=1$. The recursion

```math
p_{n,r}(j)=(n-j)^2p_{n-1,r-1}(j)-j^2p_{n-1,r-1}(j-1)
```

multiplies the leading coefficient by $-(2n-r+1)$ and increases the degree by one.

Summing by parts $r$ times transfers the differences onto $A$, giving

```math
\sum_j w_n(j)p_{n,r}(j)A(j)=(-1)^r r!\mathrm{lc}(A)\,Z_{n-r}.
```

With $A=p_{n,r}$ the result is $r!LZ_{n-r}$. Hence Cauchy–Schwarz and (1) give

```math
\frac{r!Z_{n-r}}{L}\le\sum_j w_n(j)A(j)^2
\le k\left(\frac{9t}{4x}\right)^2.
```

This is (2). For $h\sim k/2$ with $h-k/2=O(1)$, Stirling gives

```math
\log(B_k(h)/D)=\frac k2\log\left(\frac{\sqrt{27}}{4e}\right)+O(\log k).
```

More generally, at $h=\lfloor k/2-c k/\log k\rfloor$ for fixed real $c$, the right side acquires $+ck+o(k)$. This follows by using $\log((k-h)!)=(k-h)\log(k-h)-(k-h)+O(\log k)$ and continuity of the entropy terms of the two binomial coefficients. Thus for any $c<\tfrac12\log(4e/\sqrt{27})\approx0.369$, all degrees from this threshold upward are excluded for sufficiently large widths.

### An explicit range

For every $k ≥ 13$ and $h\ge\lfloor k/2\rfloor$, $B_k(h)\le D/3$. Indeed, setting $q=k-h>0$ gives

```math
\frac{B_k(h+1)^2}{B_k(h)^2}=\frac{4(4q^2-1)}{q^2 h(k+q)}<\frac{16}{h(k+q)}.
```

So take $k=2u+\epsilon$ with $\epsilon\in\lbrace 0,1\rbrace$, $h=u$, $q=u+\epsilon$, $D=(u+1)^{q-1}$. The ratio of $(B_k(u)/D)^2$ at $u+1$ to its value at $u$ is

```math
\frac{k+2}k\left(\frac{q+1}{u+2}\right)^2
\left(\frac{u+1}{u+2}\right)^{2(q-1)}
\frac{(k+q+3)(k+q+2)(k+q+1)}{u(2q+3)(2q+2)}
\frac{(q+1)^2}{(2q+2)(2q+1)}.
```

For $u ≥ 6$ it is at most

```math
\frac76\cdot1\cdot\left(\frac7{12}\right)^2\cdot
\frac{23}6\left(\frac32\right)^2\cdot\frac12\cdot\frac7{13}<1.
```

Here $(1+1/(u+1))^{q-1}\ge1+(u-1)/(u+1)\ge12/7$. Direct substitution gives $B_{13}(6)/7^6<1/3$ and $B_{14}(7)/8^6<1/3$. Consequently (2) forces $x\le3tD/4<td^m-m$ in this entire degree range. In particular a later hit requires a polynomial of lower degree. A smaller identity could also fail at a late pole, and its offending guard factor would face the same degree restriction.

## When many inputs already occur in pairs

The degree test can also use the number of inputs still varying. Suppose $r$ disjoint literal differences have been replaced by their integer lengths, with signs retained. Let $S$ contain the remaining $u ≥ 1$ offsets. For a nonzero raw polynomial $H$ of degree $h ≥ 1$ with positive real root $x$, choose **any** set $J\subseteq S$ of size $h$. Then

```math
x+\min J\le\frac94 t(k-r)^r
\sum_{j\in J}\prod_{i\in S\setminus J}|i-j|.
```

Indeed the norms of the $r$ fixed differences multiply to at most $(k-r)^r$ by the [padded matching bound](../../../../../Math/RationalExpressions/Consecutive/Matching.lean), since $2r<k$. Evaluating at $-j$ bounds $|H(-j)|$ by $\tfrac94 t(k-r)^r\prod_{i\in S\setminus\lbrace j\rbrace}|i-j|$. Interpolate $H(X)/(X-x)$ on the $h$ points $-j$. Its leading coefficient has absolute value at least one. In each term the Lagrange denominator cancels every factor for $i\in J\setminus\lbrace j\rbrace$, giving the displayed inequality.

For example, at width 11 take three paired differences and five remaining inputs. If the polynomial still has degree five, put $J=S$. The bound is $x\le (9/4)\cdot5\cdot8^3t=5760t$, strictly earlier than $7776t-5$ for any positive integer $t$. This works for every arrangement of the offsets.

For any fixed $u$, as $k$ grows this excludes all $h>\lfloor u/2\rfloor+1$ once $k$ is sufficiently large. In fact $r\le m-\lfloor(u-1)/2\rfloor$. With $a=\lfloor(u-1)/2\rfloor$, the ratio $(k-r)^r/D$ is at most $(d+a)^{m-a}/d^m=O_u(k^{-a})$ by monotonicity of the matching maximum. The sum is at most $h(k-1)^{u-h}$. Whenever $u-h<a$ the resulting bound is $o(tD)$. This leaves a question about how many leading coefficients a tree can lose while still having a large positive root.
