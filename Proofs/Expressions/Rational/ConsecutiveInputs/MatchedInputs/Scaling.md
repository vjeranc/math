# A sharp extremum for homogeneous trees

Fix $k ≥ 4$, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, and $t\ge2k-3$. The first missing positive identity satisfies this last inequality. Single differences give $1,\ldots,k-1$. Adding the outermost difference to an interior difference gives $k,\ldots,2k-4$.

Call a tree **homogeneous** if the following weight is defined. A leaf has weight 1. Multiplication adds weights, division subtracts them, and a sum or difference requires two equal weights and keeps their common weight. Write $X_i=X+i$. A nonzero rational function $f$ of the translated inputs has growth exponent $\delta$ if $f(X)\sim cX^\delta$ for some nonzero $c$.

**Theorem.** A homogeneous tree with distinct leaves among $X_0,\ldots,X_{k-1}$ and $\delta=1$ has weight $r\ge 1-m$. At this minimum weight, every solution of $f(x)=t$ at a nonnegative start satisfies

```math
x\le t d^m-m.
```

The stated maximum is attained by $X_m/\prod_{i=0}^{m-1}(X_{i+d}-X_i)$. For offsets dilated to $0,s,\ldots,(k-1)s$ the expression becomes $s^r f(X/s)$, of leading slope $c s^{r-1}$. Thus the theorem treats the largest possible exponent of $s$ in the reciprocal slope.

## Two bounds proved together

Delete any addition or subtraction of a subtree that vanishes identically after the translation, retaining signs as necessary. This preserves weight and growth and can only reduce the number of leaves. A zero factor or zero numerator could not produce a nonzero product or quotient, and an identically zero divisor is never legal. We may therefore assume each remaining subtree has nonzero value as a rational function.

For a subtree on $n$ leaves define

```math
L=\delta-2r+n,\qquad U=n+2r-2-\delta.
```

Both numbers are nonnegative by simultaneous induction. A literal gives $L=U=0$. At an internal node the following identities hold for products and quotients.

| Operation | $L$ | $U$ |
|---|---|---|
| Product | $L_1+L_2$ | $U_1+U_2+2$ |
| Quotient | $L_1+U_2+2$ | $U_1+L_2$ |

At a sum or difference of terms of weight $r$, take the raw numerator and denominator in independent variables. The two polynomials of child $i$ are homogeneous, of respective degrees $p_i,q_i$ with $p_i-q_i=r$. Both are squarefree in every variable, so $p_i\le n_i$ and $q_i\le n_i-r$. The specialized denominator has degree at most $q_1+q_2$, hence $\delta\ge-(q_1+q_2)\ge2r-n$. For the other bound pick a child $i$ of larger growth exponent, breaking ties arbitrarily. Then $\delta\le\delta_i$ and $U\ge U_i+n_j$ with $j$ the other child.

## The equality cases

A **constant block** is a nonzero constant

```math
C_{A,B}=\prod_{i\in A} X_i-\prod_{j\in B} X_j
```

with equal-sized disjoint nonempty sets. Write $C$ for a signed product of such blocks on disjoint supports, allowing the empty product.

In the raw fraction rules a denominator always misses at least one leaf. This follows by following the left child in the denominator. A numerator of degree $n$ must be a pure product. Indeed both children at a multiplication must attain their full degree, and both addition and division include a denominator in every numerator term. A denominator of degree $n-1$ requires a singleton divided by the product of the other leaves. To see this, only a leaf or a division with left denominator of maximal degree and right numerator a pure product can attain that degree.

**If $L=0$, then $f=C\prod X_i$.** The extra literals use indices outside the constant blocks. This is true at a leaf. Products propagate the equality and quotients are impossible. At a sum the lower bound is tight, forcing both children to be pure products and the result to be a constant block.

**If $U=0$, then $f=X_j/(C\prod X_i)$.** The only possibilities are a leaf or a quotient using equality on the left in the upper bound and on the right in the lower bound.

## One unit from equality

If $L=1$, products propagate the one unit to exactly one child. A quotient is impossible. The remaining exceptional vertex is a sum or difference, where $L\ge(n_1-p_1)+(n_2-p_2)$.

* If both children are pure products, their sizes are equal and $\delta=1$. The sum is an affine polynomial $H$ with nonzero slope.
* Otherwise one child is a pure product and the other has numerator degree $n_i-1$. A homogeneous tree with this last property is either a product with one pair replaced by a sum or difference, or a product over one singleton denominator. Indeed a multiplication inherits the one missing label in a single factor. A division requires a pure-product numerator child and a right child with denominator degree one below its number of leaves. At an addition the top degree requires a pure product on one side and a singleton over a product on the other. Equal weights force both sides to be singletons.

In the second case the exceptional sum must have constant raw numerator. Indeed $L=1$ and the one missing numerator label use up all slack in the lower bound at a sum. The product with a sum or difference pair cannot cancel its top coefficient of $0$ or $\pm2$ against that of a pure product, which is $\pm1$. The remaining possibility is a sum of the form

```math
\frac{\prod_{i\in A} X_i}{X_a}-\prod_{i\in B\setminus\{a\}} X_i
=\frac{C_{A,B}}{X_a}
```

up to sign, where $a\in B$ and $|A|=|B|\ge2$ because the second product is nonempty. The denominator here is **inside** the constant block's support.

Thus $L=1$ gives $C H\prod X_i$ or $C\prod X_i/X_a$, with $a$ belonging to one of the constant blocks of $C$ of size at least two on each side.

Now suppose $U=1$ and $\delta=1$. A product is impossible. A sum with $U=1$ has a singleton child, and its other child must have $U=0$, weight 1 and growth exponent equal to its number of leaves. This forces another singleton, giving a signed sum of two literals. In a quotient, $U=U_1+L_2$. Follow the left chain of quotients until the one unit occurs at a sum or in a right child.

* If it occurs at a sum then all the right factors on this chain have $L=0$. Since the final growth exponent is one, no extra moving factors can occur, and $f=(X_j+X_l)/C$.
* Otherwise the chain starts with one numerator literal and exactly one right factor has $L=1$, the others having $L=0$. That exceptional factor cannot involve $H$, as this would lower the final growth exponent below one. Thus it contributes $1/X_a$ besides its constant blocks and possible extra moving literals. The growth exponent forces exactly one extra moving literal $X_l$ across the full denominator. We get $f=X_jX_a/(CX_l)$, with $a$ in a constant block of size at least two on each side.

Since $\delta=1$, the upper bound implies $r\ge1-m$. At $r=1-m$ we have $U=n-2m-1$. Thus either $n=2m+1$ and $f=X_j/C$, or $n=k=2m+2$ and the two cases just described apply. In all three cases $C$ uses $2m$ labels.

## Comparing the blocks with matchings

For a block $C_{A,B}$ on $q$ labels per side, evaluate at $X=-i$ for each $i\in A$. Each row product $\prod_{j\in B}|i-j|$ equals $|C_{A,B}|$. The geometric mean of all perfect matching products across that block therefore equals $|C_{A,B}|$. Combine the independent matching choices for the blocks of $C$. Their geometric mean is $|C|$.

Each matching of $m$ disjoint pairs has total length at most $m(k-m)$ by taking the smallest and largest endpoints. AM–GM gives product at most $d^m$, with equality requiring all lengths $d$ and the two outermost sets of endpoints. Thus $|C|\le d^m$. If equality holds then every matching attains equality. In particular every cross distance in every block must equal $d$. This is impossible in a block of size at least two per side, since two distinct points can have at most one common point at a prescribed positive distance from both.

For $f=X_j/C$, equality $|C|=d^m$ leaves $j ≥ m$. A strict loss of at least one unit costs $t ≥ m$. For $f=(X_j+X_l)/C$ we have $2x\le t d^m$. Finally for $f=X_jX_a/(CX_l)$ the larger block forces $|C|\le d^m-1$, giving

```math
x^2\le t(d^m-1)(x+k-1).
```

Hence $x-(k-1)<t(d^m-1)$ by division by $x+k-1$. Since $t\ge2k-3\ge k-1+m$, this proves the required bound even for real starts.
