# Two products of moving inputs

The [two-input theorem](TwoInputs.md) allows two moving literals beside any number of disjoint differences. Each moving literal can be replaced by an arbitrarily large product of distinct moving literals if the start is an integer. In particular, the argument covers cancellations that depend on the exact offsets.

Let $k ≥ 11$, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, $Z=d^m$, and $W_s=(k-s)^s$. Let $t$ be a positive integer missing as a constant identity. In particular $t\ge2k-3$ by using one difference or adding an interior difference to the outermost one.

**Theorem.** Choose nonempty disjoint index sets $I,J\subseteq\lbrace 0,\ldots,k-1\rbrace$ and form

```math
U(X)=\prod_{i\in I}(X+i),\qquad V(X)=\prod_{j\in J}(X+j).
```

Take $r$ disjoint differences using other indices. Combine these $r+2$ operands once each, in any tree with the four operations. If the result is $t$ at a nonnegative **integer** start $x$, then

```math
x\le tZ-m.
```

For example, the degree of $U-V$ can fall by several units when the two index sets have the same first few power sums. The proof never needs to know those degrees. The main step tests divisibility at the negative offsets and turns the resulting bounds into a matching.

## Scalar bounds from the path between the products

As in the [two-input proof](TwoInputs.md), attach the target as an extra leaf. The path between the two products gives the equation

```math
H(X)=U(X)(C V(X)+D)-A V(X)-B=0,\qquad
M=\begin{pmatrix}A&B\\C&D\end{pmatrix}.
```

The four coefficients are integers. The equation agrees up to sign with the raw target equation, so $H$ is not the zero polynomial. Otherwise the hit, which is legal somewhere, would make $t$ an identity.

We recall the path estimates. The $N=r+1$ scalar inputs, meaning $t$ and the $r$ lengths, are partitioned among the steps. A step using a scalar branch with raw pair $(a,b)$ is one of the following matrices, up to entry signs.

```math
\begin{pmatrix}b&a\\0&b\end{pmatrix},\qquad
\begin{pmatrix}a&0\\0&b\end{pmatrix},\qquad
\begin{pmatrix}b&0\\0&a\end{pmatrix},\qquad
\begin{pmatrix}0&a\\b&0\end{pmatrix}.
```

The nonnegative majorant of each entry of $M$ at all inputs equal to 2 is at most $2^N$. Indeed the corresponding scalar numerator and denominator bounds for a step on $n$ inputs are $2^n$ and $2^{n-1}$. After dividing every entry of the step by $2^n$, the majorant matrices preserve the column bounds $0\le v\le1$, $0\le w\le1-v/2$ for a column $(v,w)$.

Write $J_s=W_s/2^s$. A monomial on $a ≥ 1$ distinct scalar inputs, possibly including further disjoint lengths, divided by its all-2 value is at most

```math
(t/2)J_{a-1}.
```

Replace one length by $t$ if the target is absent and use the matching bound on the other lengths. The empty monomial has ratio one. The function $\log J_s$ is concave, and $J_s$ is increasing through $m$. In fact $W_m/W_{m-1}>3$ for odd $k ≥ 11$ and $>4$ for even $k ≥ 12$, as checked in the two-input proof. All preceding ratios are at least as large by log concavity. Thus a polynomial of degree at most $s+1$ in distinct scalar slots, with squarefree monomials and $s ≤ m$, is bounded by its all-2 majorant times $(t/2)J_s$. In particular

```math
|A|,|B|,|C|,|D|\le tW_r.
```

Only a pure product can use all the inputs of a scalar branch in a single monomial. It does so in its numerator. Consequently at most one entry of the path matrix has a monomial using all $N$ scalar inputs. Moreover a diagonal entry can have such a monomial only when every step is diagonal. To see this, follow the coordinate through the product. A term using every input has to take the $a$ entry at every step. Any change of coordinate then goes from the second coordinate to the first, with no possible return. In particular, if $B ≠ 0$ neither diagonal entry has such a monomial.

## Reduction to equal sizes

Write $a=|I|$ and $b=|J|$. If $a=b=1$ the result follows from the two-input theorem. Otherwise $r\le m-1$. Suppose throughout that $x>tZ-m$. Then $x>0.99tZ$ and $x>100k^2$ since $t ≥ k$, $d\ge k/2$, and $m ≥ 5$. Thus $(1+k/x)^k<1.02$.

If $C ≠ 0$, division of the equation by $UV$ gives

```math
1\le tW_r(2/x+1/x^2),
```

which contradicts $Z>3W_r$. Hence $C=0$. If one of $A,D$ vanishes then the other must be nonzero and $x\le |B|\le tW_r$, again impossible.

If $a>b$, divide $DU=AV+B$ by $x^a$. The left side has magnitude at least one, and the right side is bounded by $tW_r(1.02/x+1/x^2)<1$. The argument for $b>a$ is identical with the roles exchanged. It remains to consider $a=b=p\ge2$.

## Removing zero evaluations before matching

Let $E=\lbrace z\in I\cup J:H(-z)=0\rbrace$ and put $S=I\setminus E$, $T=J\setminus E$. They cannot both be empty since $H$ is nonzero and has degree at most $p$. At every $i\in S$, the integer

```math
(x+i)\prod_{z\in E}|i-z|
```

divides the nonzero integer $H(-i)$. Indeed the distinct monic factors $X-x$ and $X+z$ for $z\in E$ divide $H$ jointly over the integers. Since $U(-i)=0$, division and the triangle inequality give

```math
x+i\le |A|\prod_{j\in T}|i-j|+|B|.
```

The factors from $J\cap E$ have canceled, and any further divisors are positive integers. There is a symmetric inequality on $T$ with $D$ in place of $A$.

Suppose $|S|\ge|T|$. Write $q=|T|$ and let $M_q$ be the largest product of lengths obtained by matching each element of $T$ to a different element of $S$. Use $M_0=1$. The geometric mean of the products over all injections $T\to S$ equals

```math
\left(\prod_{i\in S}\prod_{j\in T}|i-j|\right)^{1/|S|},
```

because each $j$ is matched equally often to each $i$. Some row product is at most this mean, and the mean is at most $M_q$. Thus

```math
x\le |A|M_q+|B|.\qquad\text{(1)}
```

When $|T|>|S|$, interchange the roles and use $D$. When the sizes agree, use $\min(|A|,|D|)$. In all cases $q=\min(|S|,|T|)$ and $M_q$ uses $q$ disjoint pairs, none of whose endpoints occur in any scalar input.

## When at most $m$ lengths remain

Suppose $r+q\le m$. If $B ≠ 0$, neither diagonal entry has a term using all $N$ scalar inputs. If $B=0$, then $E$ is empty because both $A$ and $D$ are nonzero and the index sets are disjoint. We can then use either diagonal entry, and at least one has no such term.

The chosen entry times $M_q$ therefore has degree at most $N-1+q\le m$ in distinct slots, and all-2 majorant at most $2^{N+q}\le 2^{m+1}$. It is bounded by $2tW_{m-1}$. Adding $|B|\le tW_{m-1}$ in (1) gives $x\le3tW_{m-1}\le tZ-m$, since $Z$ and $3W_{m-1}$ are integers with $Z>3W_{m-1}$ and $t ≥ m$.

## The full even window

Only $k=2m+2$, $r+p=m+1$, $q=p$ remains. In particular $E$ is empty. We have

```math
x\le M_p\min(|A|,|D|)+|B|.
```

**Equal diagonal magnitudes.** If $|A|=|D|$, their common magnitude divides $B$ because $U(x),V(x)$ are integers. Divide the entire equation by this magnitude and repeat (1). We get

```math
x\le W_p+|B|\le W_{m+1}+tW_{m-1}<\tfrac34 tZ.
```

Indeed $W_{m+1}=(m+1)^{m+1}$ lies between $Z$ and $(m+1)Z$ for $m ≥ 5$, and $t\ge4m+1$. The lower comparison follows from $(1+1/(m+1))^m<e$.

**At most three scalar inputs and unequal diagonal magnitudes.** If $N ≤ 3$ then $r ≤ 2$, $p ≥ 4$, and $k=2(p+r)\le2p+4$. By telescoping the products,

```math
|U(x)-V(x)|\le p(k-1)(x+k)^{p-1}.
```

Since $|D-A|\ge1$, the equation $(D-A)U=A(V-U)+B$ gives

```math
x\le tW_r\big(1.02p(k-1)+1\big).
```

This is impossible because $Z/W_r>4^{m-r}=4^{p-1}$ and $1.02p(2p+3)+1<0.99\cdot4^{p-1}$ for $p ≥ 4$. For the latter inequality check $p=4$ and note that the quadratic grows by a factor less than four at each step.

**At least four scalar inputs and unequal diagonal magnitudes.** We use the determinant estimate from the two-input proof, including the details because we now append $p$ lengths to each copy instead of just one.

If the path contains just one step it must be diagonal, since $A,D\ne0$ have unequal magnitudes. In a branch on $n$ scalar slots the denominator misses at least one slot. A denominator monomial of degree $n-1$ requires a singleton divided by a product of the other inputs, as follows inductively from the raw fraction rules. Its numerator has degree one. Consequently at least one diagonal entry of this single step misses two slots. After adjoining $M_p$ that entry has degree at most $N-2+p=m$ and all-2 majorant $2^{N+p}=2^{m+2}$. Its magnitude is at most $4tW_{m-1}$, and here $B=0$. This is sufficient since $4W_{m-1}<Z$.

For at least two steps, $AD=\det M$. Each step on $n$ slots contributes $\pm ab$ or $\pm b^2$, using $a,b$ for its raw components. Its all-2 majorant is at most $2^{2n}/2$. Thus the whole determinant majorant is at most $2^{2N}/4$. Each term in $ab$ misses at least $\min(n,3)$ of its $2n$ slots by the denominator observation above. Each term in $b^2$ misses at least two. Since $N ≥ 4$, fewer than four omissions in total are possible only for one translation with denominator degree $n-1$ and one other step on a singleton.

In the ordinary case take any determinant monomial using $v,w$ slots in the two copies. Then $v+w\le2N-4$. Attach $M_p$ to each copy. The resulting product divided by its all-2 value is at most

```math
(t/2)^2 J_{v+p-1}J_{w+p-1}\le(t/2)^2J_{m-1}^2.
```

The indices are at most $m+1=k/2$ and their average is at most $m-1$, so concavity applies. Inside each copy all labels are distinct. Multiplying by the all-2 bound including the two extra products yields

```math
M_p\min(|A|,|D|)\le M_p\sqrt{|AD|}\le 2t W_{m-1}.
```

In the exceptional case the translation denominator is a nonzero product of $N-2$ scalar inputs. The other step must be diagonal because a reciprocal step would give $C ≠ 0$. One of $A,D$ therefore equals this product up to sign. Adjoining $M_p$ gives a single monomial on $N-2+p=m$ slots, bounded by $tW_{m-1}$. In either case (1) gives $x\le3t W_{m-1}<tZ-m$.

This completes the proof for arbitrary product sizes. The use of integer starts occurs in the evaluation divisibility and the normalization of equal diagonal magnitudes.

## How many leading terms can two products lose?

A separate estimate bounds the moment cancellation itself. Suppose $I,J$ have equal positive size $p$, and let $L$ be the span of their union, that is, its largest index minus its smallest. Put $j=p-\deg(U-V)$. Then

```math
j\le 2\left\lceil 2^{1/4}\sqrt L\right\rceil-2.
```

Indeed the two sets have equal elementary symmetric functions through order $j-1$. By Newton's identities their power sums agree through that order, including order zero by equal cardinality. Translating so that the smallest index is zero preserves the equal sums of every polynomial of degree at most $j-1$.

Write $s=\lceil 2^{1/4}\sqrt L\rceil$. With $T_s$ the Chebyshev polynomial defined by $T_s(\cos\theta)=\cos(s\theta)$, use the polynomial

```math
F(y)=\left(\frac{1-T_s(1-2y/L)}{2s^2 y/L}\right)^2.
```

It has degree $2s-2$ and $F(0)=1$ since $T_s'(1)=s^2$. For integers $1\le y\le L$ we have $0\le F(y)\le L^2/(s^4y^2)$. Thus $\sum_{y=1}^L F(y)<2L^2/s^4\le1$. The side containing zero has strictly larger sum of $F$, contradicting the moment equalities if $j-1\ge2s-2$. This proves the estimate.
