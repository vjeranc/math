# Late hits with arbitrary polynomial denominators

The poles can be irrational, nonreal, repeated or shared between summands. The proof uses two properties of a late integer root. First, it leaves one fewer root inside every smaller circle. Second, its factor $X-x$ can be tested at the entire conjugacy class of an algebraic pole. No coprimality hypotheses are needed.

**Theorem.** For all sufficiently large $k$, the exact permanent cutoff for signed sums of disjoint quotients of polynomial trees is

```math
1+tD-m,\qquad m=\lfloor(k-1)/2\rfloor,\quad d=k-m,\quad D=d^m,
```

where $t$ is this rule's first missing positive identity. The inputs are $X+j$ for $0\le j<k$, each allowed at most once in the entire expression. Any number of summands is allowed. A numerator or denominator polynomial tree may use $+,-,\times$ in any order, with an empty denominator meaning 1.

The late-hit exclusion below is stronger. It applies to an arbitrary signed sum of **nested rational trees** satisfying the aggregate degree inequality (1), and to any positive missing identity in the full grammar. This inequality is automatic for the polynomial quotients in the theorem. It does limit the nesting that this proof can handle.

These are mathematical arguments outside Lean. The threshold is asymptotic. The earlier [theorem for split denominators](SplitDenominators.md) works at every width from 11.

## 1. Degree accounting and the reduction to a contradiction

Consider any sequence of widths $k\to\infty$ with putative late hits $x>tD-m$ at positive integer targets satisfying

```math
\tau=\log_k t\ge k/4-o(k).
```

This lower bound follows for missing identities from the positional construction, which uses only polynomial trees. In particular $\log_k x\ge \tau+k/2-o(k)$.

Choose a decomposition as a signed sum at the top, treating a single expression as one term if desired. Write the raw fractions as $A_i/B_i$, absorbing signs into $A_i$. These pairs can themselves come from arbitrary division trees. Require the hit to be legal, omit summands with identically zero numerator, and assume the sum is not identically $t$. All polynomials below have integer coefficients. Let $a_i,b_i$ be the ordinary degrees in distinct symbols, and $p_i,q_i$ the degrees after the consecutive substitutions. Put

```math
\alpha_i=a_i-p_i,\qquad \beta_i=b_i-q_i,\qquad n_i=p_i+2\alpha_i,\qquad
n=\sum_i n_i,\quad q=\sum_i q_i,\quad \beta=\sum_i\beta_i.
```

The required inequality is

```math
\boxed{\quad n+q+2\beta=\sum_i(2a_i-p_i+2b_i-q_i)\le k.\quad} \qquad\text{(1)}
```

In particular $n_i\ge1$ because every raw numerator monomial uses at least one label. For a polynomial tree on $N$ labels, $2a-p\le N$ after pruning identically zero subtrees. This is the bound from [the polynomial degree lemma](Quotients.md). Applying it separately to numerator and denominator proves (1) for the stated theorem. If pruning produces a sign, keep it in the coefficients. Pruning preserves the rational function and the hit.

Write

```math
Q=\prod_i B_i,\quad P=\sum_i A_i Q/B_i,\quad H=P-tQ,\quad h=\deg H\ge1.
```

These are the unreduced raw polynomials of the signed sum, with $H(x)=0$. Write $a,b$ for the ordinary degrees of $P,Q$, so $b=q+\beta$. Put $z_i=p_i-q_i$ and $v=\max_i z_i$. Then

```math
2a\le k+\max(q,h),\qquad 2b\le k-n+q. \qquad\text{(2)}
```

Indeed, the ordinary degree of term $i$ in $P$ is $a_i+\sum_{j\ne i} b_j$. Twice this is at most $k+q+z_i-\sum_{j\ne i}n_j-2\beta_i$. If $v ≤ 0$ we are done. If a positive maximum is unique, $h=q+v$. If tied, for each $i$ some other summand has $n_j\ge v$.

Use the necessary degree test in [Section 9 of the interpolation argument](Entropy.md#9-how-much-cancellation-could-still-matter). There is an integer $s\ge k/4-o(k)$ such that

```math
a>m+s+L(h)\qquad\text{or}\qquad b>m+L(h),\qquad\text{(3)}
```

where $L(h)=0$ for $h ≤ 3$ and $L(h)=\lfloor(h-1)/2\rfloor$ otherwise. We use $2L(h)\ge h-3$. This test applies with a missing target, or more generally with $H ≠ 0$ and the same numerical lower bound on $t$, subject to the qualification below.

**Qualification on targets.** The even-width rigidity proof in [the central evaluation proof](Entropy.md) uses that $t$ cannot equal $d^g\pm1$ for $1\le g\le m-1$. These numbers are polynomial identities in the window. We require this exclusion throughout, as is automatic for the missing identities here. All other uses of the target are numerical.

## 2. Heights and a general resultant test

For a nonzero polynomial $U=c\prod(X-\gamma)$ define

```math
M_k(U)=|c|\prod_\gamma \max(k,|\gamma|).
```

It is multiplicative and at least $k^{\deg U}$ for integral $U$. It is at most the sum of absolute coefficients weighted by $k^j$ in degree $j$, by the circle mean formula for $\log|U|$ on radius $k$. Conversely that sum is at most $2^{\deg U}M_k(U)$ by multiplying out.

A raw component $U$ of ordinary degree $a_U$ has

```math
M_k(U)\le e^{O(k)} k^{a_U}.
```

Each monomial uses a subset of the input labels, has coefficient $\pm1$, and its weighted sum after substitution is at most $(2k)^{a_U}$. When multiplying components on disjoint labels the exponential overhead is still $e^{O(k)}$, since each exponent is bounded by an absolute constant times the number of labels in that component. A sum of at most $k$ such products costs at most an additional factor $k$. Consequently, for $r ≥ k$ and $|z|\le 2r$,

```math
|U(z)|\le e^{O(k)} k^{a_U-\deg U} r^{\deg U}. \qquad\text{(4)}
```

At $x$, the leading term of every $B_i$ dominates since each lower coefficient is at most $e^{O(k)}k^{b_i-j}$ in degree $j$, $\beta_i\le k/2$, and $x\ge k^{(3/4-o(1))k}$. In particular $|B_i(x)|\ge x^{q_i}/2$ for large $k$.

**Resultant test for any tree.** Suppose $H=(X-x)J$ with integral $H,J$, $\deg H\le k$, and

```math
H\equiv U\pmod B,\quad \deg U\le k,\quad B(x)\ne0,\quad
\deg B-\deg H\ge c_0 k,\quad \log_k M_k(B)\le\deg B+o(k)
```

for a constant $c_0>0$ and integral polynomials $U,B$ of degrees at most $k$. Then $U ≠ 0$ and

```math
\log_k x\le\log_k M_k(U)+o(k). \qquad\text{(5)}
```

Here $x\ge k^{(3/4-o(1))k}$ as before. Require $H$ and $B$ to be nonzero. No restrictions on how $H$ was made enter this lemma.

Factor $B$ into its content and powers of primitive irreducible polynomials $G$. Those with $v_G(H)<v_G(B)$ account, counted with their multiplicities in $B$, for degree at least $\deg B-\deg H$. As every excess $\log_k M_k(G)-\deg G$ is nonnegative, one such factor of degree $g$ satisfies $\log_k M_k(G)\le g+o(g)$, meaning the excess divided by $g$ tends to zero. Set $j=v_G(H)$. By Gauss's lemma,

```math
L=J/G^j,\qquad V=U/G^j
```

are integral since $G(x)\ne0$ and $G^{j+1}\mid H-U$. At every root $\gamma$ of $G$,

```math
V(\gamma)=(\gamma-x)L(\gamma)\ne0.
```

Writing $c$ for the leading coefficient of $G$, the nonzero integer resultant gives $|c|^{\deg L}\prod |L(\gamma)|\ge1$. Also

```math
\log_k |c|+\sum_\gamma \log_k\max(1,|\gamma|/k)=o(g).
```

Thus every $|\gamma|\le k^{1+o(k)}<x/2$. Multiplication over the conjugates gives

```math
(x/2)^g\le |c|^{\deg L}\prod |V(\gamma)|
\le |c|^{\deg L}(2^k M_k(U))^g
\prod_\gamma\max(1,|\gamma|/k)^{\deg V}.
```

We used $M_k(V)\le M_k(U)$. Taking logarithms to base $k$ and dividing by $g$ proves (5).

For an explicit version set $E=(\log_k M_k(B)-\deg B)/(\deg B-\deg H)$. The same averaging gives a factor $G$ with excess at most $Eg$. Provided $x>2k^{1+kE}$, we obtain

```math
\log_k x\le\log_k M_k(U)+ (k+1)\log_k 2+kE.
```

This last inequality needs only $\deg B>\deg H$ and the preceding algebraic assumptions, without asymptotic bounds on the degrees or heights except that all degrees are at most $k$.

## 3. The case $h ≥ q$

By (2) and (3), $b>m+L(h)$, so $q\ge n+2L(h)$ and $n ≤ 3$. If $v ≤ 0$, (4) and the denominator bound at $x$ give $|F(x)|\le e^{O(k)}k^3<t$, where $F=\sum A_i/B_i$.

If the positive maximum is unique, $n+v\le h-2L(h)\le3$. Since $n ≥ v$, this forces $v=1$ and $n ≤ 2$. The positive summand uses $n_i\ge q_i+1$ and $q ≥ n$, so a second summand is necessary. Thus $n=2$, both numerators are linear with nonzero integral slopes, the positive summand has $q_i=0$, and the other has $q_j=q\ge2$. The constant denominator has $2b_i\le k-2-q\le k-4$, so $b_i\le m-1$. The central single-component estimate from [the central bound](Entropy.md) gives $|B_i|\le D(e/d)e^{1/d}=o(D)$. Hence the first summand has size at least $(x/2)/o(D)$, much larger than $t$, while the other has size $o(1)$ by (4).

If the positive maximum is tied, the two positive summands cannot exhaust the list since $q ≥ n$. Thus $n=3$ and there are two linear numerators over constant denominators, plus one linear numerator over a denominator of degree at least three. Indeed $n=3$ gives $h\ge q\ge3+2L(h)$, forcing $h=q=3$. The slopes of the first two fractions cancel. Their sum has size at most $e^{O(k)}k$, and the last fraction is negligible at $x$. This again contradicts $F(x)=t$.

## 4. The cost of the limiting constant when $h<q$

Here $F(\infty)=t$. Put

```math
S=\{i:z_i\ge0\},\qquad R=\{i:z_i<0\},\qquad W=\max_{i\in S}(z_i+\alpha_i).
```

There is at least one summand in $S$. Use subscripts on sums such as $q_S,n_R,\beta_S$ for restriction to these sets, and $Q_S,Q_R$ for the corresponding denominator products. Then

```math
n_S\ge q_S+2W,\quad \tau\le W+\beta_S+o(k),\quad
q+q_S\le k-2\tau+o(k). \qquad\text{(6)}
```

For the first inequality choose $i$ attaining $W$. Every positive $z_i$ has some other $z_j\ge z_i$ since the largest positive order must be tied. For the second, the coefficient of degree $q_S$ in $\sum_{i\in S} A_i Q_S/B_i$ is $t$ times the nonzero integer leading coefficient of $Q_S$. The ordinary degree of the sum is at most $q_S+\beta_S+W$. Use the weighted coefficient estimate from Section 2. The last inequality follows by (1).

We first rule out the simultaneous limits below.

```math
q_R=k/2+o(k),\quad \beta=o(k),\quad q_S=o(k),\quad n_R=o(k),\quad h=o(k). \qquad\text{(7)}
```

Indeed take $B=Q_R$ and $U=\sum_{i\in R} A_i Q/B_i$ in (5). The other terms of $H$ are divisible by $B$. Here $\log_k M_k(B)\le q_R+o(k)$ and $\log_k M_k(U)\le q+\beta+n_R+o(k)\le k/2+o(k)$. This contradicts the size of $x$.

## 5. How many denominator roots must escape?

Set $J_R=q_R-h+1$. Consider the two alternatives of (3).

* If $a>m+s+L(h)$, use $2a\le k+q_R$. For terms in $S$, the degree is at most $q+\beta+W$, so apply (1) and $n_S\ge q_S+2W$. For terms in $R$ use $2(a_i+\sum_{j\ne i} b_j)\le k+q+z_i-\sum_{j\ne i}n_j-2\beta_i\le k+q_R$. Thus $q_R\ge k/2+h-o(k)$. By (6), $q_S,h=o(k)$ and $q_R=k/2+o(k)$. Furthermore $n_R+2\beta_R=o(k)$ by (1) and (6). In particular $W\le k/4+o(k)$ and $J_R\ge k/2-o(k)$.
* If $b>m+L(h)$, then $q\ge n+2L(h)$ by (2). Therefore $q_R\ge 2W+n_R+2L(h)$, and

```math
J_R\ge2W+n_R-2,\qquad k\ge4W+2n_R+2\beta.
```

Since $W+\beta_S\ge\tau-o(k)$, this gives $n_R\le k/4+o(k)$ and $W\le k/4$.

In the first alternative, $n\ge2W$ and $q\ge k/2-o(k)\ge2W-o(k)$ by the preceding bounds. Thus in both alternatives,

```math
k\ge4W+2\beta-o(k),\qquad n_R\le k/4+o(k).
```

If $W\ge\tau-o(k)$ along any subsequence, necessarily $W=k/4+o(k)$ and $\beta=o(k)$. In the second alternative the bounds on $q_R$ and $k$ now give $q_R=k/2+o(k)$, $q_S,n_R,h=o(k)$ as well. In either alternative we get the impossible configuration (7). Thus, passing to a subsequence, $\tau-W\ge\epsilon k$ for some $\epsilon>0$. We must have $v>0$, since if $v=0$, the limit at infinity is just the sum of the leading coefficient ratios of the zero-order terms, giving $\tau\le W+o(k)$ by Section 2.

There are summands in $R$. In the first alternative this follows from $q_R=k/2+o(k)$ and in the second from $q_R\ge2W\ge2$. Therefore $n_R\ge1$. Since $1\le v\le W$ are integers, in either alternative

```math
J_R\ge 3v/2, \qquad\text{(8)}
```

apart from the possible second-alternative case $W=v=1$, $n_R=1$, $J_R=1$. Indeed the first alternative gives $J_R\ge k/2-o(k)$ with $v\le k/4+o(k)$. In the second alternative $2W-1\ge3W/2$ for $W ≥ 2$.

Now choose a sufficiently large absolute constant $C$ and set

```math
\sigma=\frac{\tau-W-Ck/\log k}{v}>0,\qquad r=k^{1+\sigma}.
```

Here $\log$ without a subscript is natural. We have $2r<x$ for large $k$ since $v ≥ 1$ and $x>tD-m$.

There is a radius $r'\in[r,2r]$ on which **simultaneously** $|B_i(z)|\ge e^{-2k}r^{q_i}$ for all $|z|=r'$ and all $i$. To see this, integrate

```math
\sum_{\gamma:Q(\gamma)=0}\max(0,-\log |u-|\gamma|/r|)
```

over $1\le u\le2$, counting multiplicities. Each term integrates to at most $2\int_0^1-\log u\thinspace du=2$. Choose a point with sum at most $2k$, take $r'=ur$, and use $|z-\gamma|\ge\big||z|-|\gamma|\big|$ and integrality of leading coefficients.

On that circle, by (4),

```math
\left|\frac{A_i(z)}{B_i(z)}\right|\le e^{O(k)} k^{\alpha_i+(1+\sigma)z_i}.
```

The exponent is at most $W+\sigma v=\tau-Ck/\log k$ for $i\in S$. For $i\in R$ it is at most $\alpha_i\le n_R/2\le k/8+o(k)$. Taking $C$ large gives $|P|<t|Q|$ on the entire circle. By Rouché's theorem, $Q$ and $H$ have the same number of roots inside. The root $x$ of $H$ lies outside, so at most $h-1$ roots of $Q$ lie inside. At least $J_R$ roots of $Q_R$ and $q-h+1$ roots of $Q$ have modulus at least $r$. Counting their contributions to the two Mahler measures gives

```math
\beta_R\ge J_R\sigma-o(k),\qquad \beta\ge(q-h+1)\sigma-o(k). \qquad\text{(9)}
```

Whenever (8) holds this yields $\beta_R\ge\tfrac32(\tau-W)-o(k)$. In conjunction with (6),

```math
k\ge4W+2\beta-o(k)\ge4\tau+(\tau-W)-o(k)>k,
```

a contradiction.

## 6. The small exception in the count

In the second-alternative exception $W=v=1$, $n_R=1$, $J_R=1$, we have $q_R=h$ and $h\ge3+2L(h)$. Thus $h=q_R=3$. The strict inequality $h<q$ forces $q_S\ge1$. If $q_S\ge2$, (9) gives $\beta\ge3(\tau-1)-o(k)>k/2$, impossible. So $q_S=1$.

There is just one proper summand $A_R/B_R$ with $p_R\le1$, using the subscript $R$ here for that single term. The equation is

```math
H=E B_R + A_R Q_S,\qquad E=\sum_{i\in S} A_i Q_S/B_i-tQ_S.
```

The second term has degree at most two. Since $\deg H=\deg B_R=3$, $E$ is a nonzero integer constant. But $|B_R(x)|\ge x^3/2$, whereas $|A_R(x)Q_S(x)|\le e^{O(k)}k^{k/2} x^2=o(x^3)$ by (4). This contradicts $H(x)=0$ and finishes the exclusion.

## 7. Permanent cutoff and limits

The lower witness $(X+m)/\prod_{j<m}((X+j+d)-(X+j))$ is a single polynomial quotient. For smaller targets the identities remain available at late starts since every divisor here is a polynomial tree, and [the polynomial guard estimate](Quotients.md) already proves that its nonzero polynomial cannot vanish at a late integer. This proves the claimed permanent cutoff for the class in the theorem.

The proof of the exclusion works directly for arbitrary nested terms obeying (1). For example it permits nested divisions and products which distribute disjoint polynomial factors between the two raw components. It also permits terms costing more than their own number of labels in (1) when other terms provide enough slack.

The obstruction to a full result is that raw numerator and denominator may use the same labels heavily. For instance take

```math
Y_0\left(\frac{Y_1}{Y_2Y_3}+\frac{Y_4}{Y_5Y_6}+\frac{Y_7}{Y_8Y_9}\right).
```

This is a single term at the top. Its numerator and denominator degrees are both six, with both degrees surviving specialization. It costs twelve in (1) on ten labels. The theorem does not show that a hypothetical unrestricted late hit admits a representation satisfying (1). The resultant test (5) itself needs no such restriction.
