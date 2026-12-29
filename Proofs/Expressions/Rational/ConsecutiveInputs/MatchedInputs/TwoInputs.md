# When two inputs still vary

This is a mathematical argument outside Lean. The [one-input result](README.md) is formalized.

Let $k ≥ 11$, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, $W_s=(k-s)^s$, and $Z=W_m=d^m$.
Let $t$ be any positive integer that cannot be made identically on this window. In particular $t\ge2k-3$. Single differences give $1$ to $k-1$, and the outermost difference plus an interior difference gives $k$ to $2k-4$.

**Theorem.** Take two literals $U=X+i$, $V=X+j$ and $r$ differences of other inputs. Use each of these $r+2$ operands once in any tree with the four operations. All $2r+2$ original offsets must be distinct. If this tree gives $t$ at a nonnegative start $x$, then

```math
x\le tZ-m.
```

Here $r ≤ m$, with $r=m$ possible only for even $k$. A negative difference can be handled by its sign. The result holds even for real starts.

## Following the path between the inputs

Attach the target as another leaf and clear denominators without cancelling. Orient the equation from $V$ towards $U$. The result is

```math
U(CV+D)=AV+B,\qquad M=\begin{pmatrix}A&B\\C&D\end{pmatrix}.
```

Indeed each addition vertex expresses one of three values as a signed sum of the others. Each multiplication vertex expresses it as a product or quotient. In homogeneous numerator and denominator coordinates these are polynomial identities, so solving along a different path requires no division at the hit. In particular a zero multiplier causes no exception. The cross product on the displayed equation agrees up to sign with the original raw target polynomial. It cannot vanish identically, since the assumed hit makes every original division legal somewhere and $t$ is a missing identity.

A **slot** is a scalar input position. Two equal lengths occupy different slots. The off-path branches partition the $N=r+1$ scalar inputs, namely $t$ and the $r$ lengths. If a branch has raw pair $(p,q)$, the corresponding step of $M$ is, up to entry signs, one of

```math
\begin{pmatrix}q&p\\0&q\end{pmatrix},\quad
\begin{pmatrix}p&0\\0&q\end{pmatrix},\quad
\begin{pmatrix}q&0\\0&p\end{pmatrix},\quad
\begin{pmatrix}0&p\\q&0\end{pmatrix}.
```

We use a nonnegative majorant, replacing every subtraction in the raw rules by addition and ignoring signs. Every monomial is squarefree in the scalar slots. On setting all scalar inputs to 2, divide a branch on $n$ slots by $2^n$. Its normalized numerator is at most 1 and denominator at most $1/2$. This follows by induction from the raw rules. Thus the four normalized steps are bounded entrywise by

```math
L=\begin{pmatrix}1/2&1\\0&1/2\end{pmatrix},\quad I,\quad I,\quad
R=\begin{pmatrix}0&1\\1/2&0\end{pmatrix}.
```

Every normalized entry is at most 1. Both columns of $I$ lie in the invariant region $0\le a\le1$, $0\le b\le 1-a/2$ for the column $(a,b)$. The two maps send it into itself by direct substitution.

## Bounding a monomial

A product of $s$ disjoint lengths is at most $W_s$ by the [matching bound](../../../../../Math/RationalExpressions/Consecutive/DisjointDifferences.lean). Put $J_s=W_s/2^s$. The logarithm $s\log((k-s)/2)$ is concave, and $J_s$ is increasing through $m$. In fact

```math
W_m/W_{m-1}=d(1+1/d)^{-(m-1)}
```

exceeds 3 for odd $k ≥ 11$ and 4 for even $k ≥ 12$. Check $m=5$ for each parity. The log ratio increases with $m$ since $1/d>\log(1+1/d)$.

A term on $a ≥ 1$ slots, divided by its all-2 value, is at most $(t/2)J_{a-1}$. If it lacks $t$, replace any one of its lengths by $t$. The empty term has ratio 1. Consequently a polynomial with all terms on at most $s+1$ slots, $0\le s\le m$, is bounded by its all-2 majorant times $(t/2)J_s$. This also works after adjoining the disjoint length $\Delta=|i-j|$.

## A genuine quadratic

If $C ≠ 0$, the normalized sum of diagonal majorants is at most $1/2$. To check this, drop the identity matrices. With only swaps an odd number is required and the trace vanishes. Otherwise there must be both letters. Cycle the word inside its trace, remove factors $R^2=I/2$, and use $RL^a\le RL$ entrywise for $a ≥ 1$. If all the swaps disappear, at least one factor $1/2$ was removed and $\mathrm{tr}(L^a)\le1$. In the remaining case $\mathrm{tr}((RL)^s)\le1/2$ for $s ≥ 1$, since its first two values are $1/2,1/2$ and the recurrence has coefficients $1/2,1/8$.

The monomial bound now gives $|A|+|D|\le tZ/2$ and $|B|\le tZ$. Because $C$ is a nonzero integer,

```math
x^2\le (tZ/2)(x+k+1).
```

This fails for $x>tZ-m$, since then $x>3tZ/4$ and $x>2(k+1)$.

## A linear equation

Now $C=0$. Necessarily $D-A\ne0$, since the equation has a solution and is not an identity. Writing the equation first in $U$, then in $V$, gives

```math
|D-A|x\le |B|+\Delta\min(|A|,|D|). \qquad\text{(1)}
```

In a scalar branch, only a pure product can have a term containing all its slots. That term lies in the numerator. In the matrix product at most one entry can have a full term, because each step has at most one such entry.

If $r\le m-1$, we have $|B|\le tW_{m-1}$. At least one of $A,D$ lacks a full term, so it still uses at most $m$ slots after adjoining $\Delta$. Each diagonal majorant at all 2s is at most $2^N$ by the same invariant region, starting with either column of $I$. Thus $\Delta\min(|A|,|D|)\le 2tW_{m-1}$. This suffices by the strict integer inequality $3W_{m-1}<Z$ and $t ≥ m$.

It remains to consider $r=m$, hence $k=2m+2$.

### When the upper-right entry has no full term

The loss of one slot gives $|B|\le2tW_{m-1}$. For a scalar branch of size $n$, its raw denominator misses at least one slot. A denominator term of degree $n-1$ requires a singleton divided by a product of the other slots, by induction on the division rule. Its numerator then has degree 1. Thus $pq$ misses at least $\min(n,3)$ slots out of two copies of the branch. This bound holds also for $q^2$ except when $n ≥ 3$ and $q$ misses just one slot.


For a single matrix, $C=0$ rules out a nonzero reciprocal step. A translation has equal diagonal magnitudes. If their signs agree there is no nonidentity hit. Otherwise (1) can be replaced directly by $2x\le |B|/|q|$ from the sum of the two inputs. A diagonal step has $B=0$ and at least one of $p,q$ misses two slots. Adjoining $\Delta$ bounds that entry times $\Delta$ by $4tW_{m-1}$.

With at least two steps, use $AD=\det M$. Each step contributes $\pm pq$ or $\pm q^2$. The product of these determinant majorants at all 2s is at most $2^{2N}/4$. Each term misses at least four of the $2N$ slots, with one exception discussed below. Indeed a step on $n$ slots costs at least $\min(n,3)$ omissions for $pq$ and at least two for $q^2$. Since $N=m+1\ge6$, fewer than four omissions require a single translation with just one other step on a singleton.

Attach $\Delta$ once to each copy of the scalar inputs. If a term of the determinant used $a,b$ slots respectively, each copy is now nonempty. The attached product divided by its all-2 value is at most

```math
(t/2)^2 J_a J_b\le (t/2)^2 J_{m-1}^2,
```

by concavity and $a+b\le 2N-4=2m-2$. Each copy uses distinct labels internally even though the two copies may overlap. One of $a,b$ may be $m+1$. The disjoint length bound and concavity both hold through $m+1=k/2$. Only the average needs to be at most $m-1$. Restoring the all-2 bound including the two new factors gives

```math
\Delta\min(|A|,|D|)\le\Delta\sqrt{|AD|}\le 2tW_{m-1}.
```

In the exception the translation has $q$ of degree $n-1$, so $q$ is a nonzero product. The singleton step must be diagonal since $C=0$. One of $A,D$ equals $\pm q$. After adjoining $\Delta$ this gives at most $tW_{m-1}$ by the monomial bound. Thus in every case $x\le4tW_{m-1}\le tZ-m$.

### When the upper-right entry has a full term

Every branch is a pure product. Following the full term from the second coordinate to the first, the only possible moves are diagonal scaling, a single transition to the first coordinate, then diagonal scaling. A reciprocal transition would give $C ≠ 0$. Thus the equation is

```math
U=\pm F(\pm V/G\pm L),
```

where $F,G,L$ partition the scalar inputs into three products, $L$ nonempty. Now $|B|=FGL\le tZ$ and the diagonal magnitudes are $F,G$.

If the length product is below $Z$, it is at most $Z-d^{m-2}$. The lengths are positive integers with sum at most $md$. For sum below $md$, increasing to sum $md-1$ and balancing gives at most $(d-1)d^{m-1}$. At sum $md$ a transfer of one unit from longest to shortest strictly increases the product until all lengths agree. The last unequal list has one $d-1$, one $d+1$ and all other lengths $d$.

Since $m ≥ 5$ and $t\ge4m+1$,

```math
t d^{m-4}\ge(4m+1)(m+2)\ge k^2,\qquad
t d^{m-2}-(k-1)\sqrt{tZ}\ge\sqrt{tZ}\ge m.
```

Using $\min(F,G)\le\sqrt{tZ}$ in (1) proves the claim in this case. The same inequalities suffice for length product $Z$ if $|D-A|\ge2$.

Finally suppose the product is $Z$ and $|D-A|=1$. Equality in the matching bound forces $m$ lengths $d$ between the outermost offsets and leaves the middle two offsets $m,m+1$ free. Since $|F-G|=1$, the two products cannot share a factor $d$. Two powers of $d ≥ 7$ cannot differ by one. So one product must be $t$ itself and the other $d^a$ with $1\le a\le m$. But $t=d^a\pm1$ is an identity using $a$ of the paired differences and the difference between the two middle inputs. This contradicts the hypothesis on $t$ and completes the proof.

## Why the missing-identity hypothesis matters

At width 8 write $X_i=X+i$ and $D_a=X_{a+5}-X_a$ for $a=0,1,2$. Then

```math
\frac{X_4}{X_3/(D_0D_1)-D_2}=26
\quad\text{at }X=3272.
```

This is later than $26\cdot5^3-3=3247$. The tree is nonconstant, yet its target is also the identity $D_0D_1+(X_4-X_3)$. A bound on the roots of every nonconstant tree at every large target would be false. The last step of the proof uses exactly the distinction this example illustrates.
