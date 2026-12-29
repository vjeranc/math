# A cancellation that cannot be removed on the same labels

[Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [Example](Dilation.lean) · [Lower bound](Obstruction.lean)

**Some cancellations are unavoidable.** With twelve inputs we can make a sum of four fractions whose numerator drops from degree seven to a constant. For sufficiently widely spaced inputs, every replacement using at most twelve inputs from the same window loses at least seven degrees. This includes replacements using previously unused offsets.

Lean proves the twelve-input result for every integer dilation $h\ge10^{12}$. The proof below sharpens that threshold and gives a family using the whole window. The sharpening and the packing arguments are outside Lean. The [cutoff question](../IdentityRecovery/README.md) remains open. In fact, a separate [divisibility argument](../MatchedInputs/SplitDenominators.md) excludes late hits for sums of fractions of the form used in the twelve-input example.

## What kind of replacement is impossible?

A tree on $n$ distinct labels has a raw numerator with two degrees. Write $a$ for its ordinary degree in the independent leaf symbols, and $p$ for its degree after substituting $Y_i=X+i$. A polynomial tree satisfies $2a\le n+p$. For fractions, can we recover this bound by replacing the tree with an equivalent one that uses a subset of its original labels?

**No.** There is a family on twelve labels for which every equivalent tree on the same labels or a subset has $a-p\ge7$. This holds even if the replacement can increase the denominator degree and introduce common factors. Allowing arbitrary labels of the full window makes a single sparse copy easy to replace. Packing many copies restores the obstruction even with that freedom.

## The identity

Fix a positive integer $h$ and write $z=X+19h$. For a signed integer $a$, the notation $z+ah$ stands for the single input $Y_{(19+a)h}$. Put

```math
F(a,b,c)=\frac{z+ch}{(z+ah)(z+bh)}.
```

Then

```math
\begin{aligned}
&F(1,-7,-19)-F(5,-8,-16)-F(-1,7,19)+F(-5,8,16)
\\ &\hspace{2em}=\frac{362880\,h^7}{\displaystyle\prod_{j\in\{1,5,7,8\}}(z^2-j^2h^2)}.
\end{aligned}
```

The twelve distinct indices are $h$ times $0,3,11,12,14,18,20,24,26,27,35,38$. All divisions are legal at nonnegative starts.

Here is a short check. For $h=1$, the common fraction has the partial fractions in $z^2$

```math
\frac{-5}{z^2-1}
+\frac{210}{13(z^2-25)}
-\frac{21}{z^2-49}
+\frac{128}{13(z^2-64)}.
```

Indeed each coefficient is $362880/\prod_{l\ne j}(j^2-l^2)$ for $j,l\in\lbrace 1,5,7,8\rbrace$. To check the left side, use

```math
F(a,b,c)=\frac{c-a}{b-a}\frac1{z+a}
+\frac{b-c}{b-a}\frac1{z+b}
\qquad(h=1).
```

Combining opposite poles gives the four displayed coefficients. Replacing $z$ by $z/h$ and dividing both sides by $h$ proves the formula for every $h$. In independent leaf symbols, each term of the cleared numerator is a product of seven labels. Hence $a=7$ and $p=0$ for the original tree.

## The obstruction

Let $P(z),Q(z)$ be the specialized, uncanceled integer polynomials of any equivalent tree on a subset of the twelve labels. Agreement at infinitely many legal starts suffices. Write $D(z)$ for the monic degree-eight denominator in the identity. Then

```math
P(z)D(z)=362880\,h^7 Q(z).
```

Comparison of leading coefficients gives

```math
|\mathrm{lc}\,P|\ge 362880\,h^7.
```

This comparison still works if $P$ is no longer constant.

In any tree with distinct labels, each raw component has squarefree monomials with coefficients $\pm1$, and the two components have disjoint monomial supports. At a binary operation, restriction to the disjoint child variable sets recovers the chosen pair of child monomials. The assertion follows by induction from the fraction rules.

To obtain the coefficient of $z^p$, each of the twelve labels can be absent, supply $z$, or supply a constant of magnitude at most $19h$. Thus at most $3^{12}$ signed terms contribute, each with at most $a-p$ constant factors. The same bounds apply to **any** twelve or fewer labels in $0,\ldots,38h$, since they lie within $19h$ of the center. If $a-p\le6$ we would have

```math
362880\,h^7\le |\mathrm{lc}\,P|\le3^{12}(19h)^6.
```

This is impossible for $h\ge10^8$. Consequently $a-p\ge7$ for every such representation. Since $n ≤ 12$,

```math
2a-n-p=2(a-p)+p-n\ge2.
```

The given representation is optimal both in ordinary numerator degree and in the difference $a-p$ for these dilations.

The [shared Lean bound](../../../../../Math/RationalExpressions/Consecutive/DegreeLoss.lean) works in the uncentered variable and gives $362880h^7(38h)^p\le4^{12}(38h)^a$. This suffices at $h\ge10^{12}$. The [evaluation lemma](../../../../../Math/RationalExpressions/Consecutive/RawEvaluation.lean) justifies clearing the two raw denominators from agreement at infinitely many defined starts.

## An arbitrarily large discrepancy

For $r ≥ 1$, multiply $r$ copies translated by $0,39h,\ldots,39(r-1)h$. They use $12r$ distinct labels. The product has constant numerator $(362880\thinspace h^7)^r$ over a monic polynomial. The given expression has $a=7r$ and $p=0$.

For any equivalent expression on the same labels or a subset, apply the same coefficient comparison in $X$. All offsets are at most $39rh$. If $a-p\le7r-1$, we obtain

```math
362880^r h^{7r}\le3^{12r}(39rh)^{7r-1}.
```

Choose $h>3^{12r}(39r)^{7r-1}/362880^r$. Now $a-p\ge7r$ for every such expression and $2a-n-p\ge2r$. In particular no constant additive slack repairs the proposed inequality.

One can also keep the width polynomial in $r$ while retaining a linear obstruction. Choose $h=(100r)^{16}$. If $a-p\le13r/2$, the coefficient comparison would imply

```math
362880\sqrt h\le 3^{12}(39r)^{13/2},
```

which fails for every $r ≥ 1$. Thus $2a-n-p>r$ in a window of width $O(r^{17})$.

## What changes if new labels are allowed?

Using any labels in $0,\ldots,38h$, one can keep the same degree-eight denominator and make the constant numerator with just four factors. Write

```math
S(a,b)=\sum_{j=0}^{h-1}\big(Y_{bh+j}-Y_{ah+j}\big).
```

Then

```math
S(1,13)\, S(3,21)\, S(5,29)\,
\big((Y_{35h}-Y_0)+(Y_{37h}-Y_{2h})\big)
=(12h^2)(18h^2)(24h^2)(70h)=362880\,h^7.
```

The intervals $[ah,(a+1)h)$ for $a=1,3,5,13,21,29$ are pairwise disjoint. They omit the four labels in the last factor and the eight denominator labels. Each factor is linear in its own input symbols. This is a legal degree-four numerator for every $h ≥ 1$.

Four is minimal for large $h$. If an alternative numerator had degree at most three, the sum of absolute coefficients after substituting $Y_i=z+i-19h$ would be at most

```math
1+W+W^2+W^3\le (1+W)^3,\qquad
W=\sum_{i=0}^{38h}(1+|i-19h|)=361h^2+57h+1.
```

Indeed each squarefree monomial of degree $j$ contributes at most the product of its $j$ coefficient sums, and their sum is bounded by $W^j$. Since $1+W\le420h^2$, the leading coefficient would have magnitude at most $420^3h^6<362880 h^7$ for $h ≥ 205$, a contradiction.

## An obstruction even with the whole window available

The preceding four-factor replacement uses the empty space around one sparse copy. We can remove this freedom by packing the window before asking for a replacement.

**A finite construction.** Set $k=39M$ with $M$ even. Use $M$ copies of the identity with $h=M$, shifted by $s=0,\ldots,M-1$. Their labels are distinct since each copy has a different residue modulo $M$. List the remaining $27M$ labels in increasing order and pair the first half with the second half in order. Each of the $27M/2$ positive differences is at least $27M/2$. Multiply the $M$ copies and all these differences.

This tree uses every label once. It has a constant numerator $C$ over a monic polynomial, where

```math
C\ge (362880 M^7)^M (27M/2)^{27M/2}.
```

Now permit a replacement to use **any subset of the full window**. The leading-coefficient argument still gives

```math
C\le 3^k k^{a-p}.
```

If $a-p\le k/2$, raising both bounds to the power $1/M$ gives

```math
M\le\frac{3^{39}39^{39/2}}{362880(27/2)^{27/2}}<10^{29}.
```

For example $M=10^{30}$ gives a counterexample without any asymptotic argument. As $M$ grows, the displayed bounds give $a-p\ge(41/78-o(1))k$.

**A denser construction.** One can get the stronger bound

```math
a-p\ge\left(\frac7{12}-o(1)\right)k
```

for every sufficiently large window size, with a different tree at each width. Only elementary digit arithmetic is needed.

Write $S=\lbrace 0,3,11,12,14,18,20,24,26,27,35,38\rbrace$. Take $b$ base-39 digits, allowing initial zeroes. For every number in $0,\ldots,39^b-1$ having a digit in $S$, find the first such digit from the left. Keep all other digits fixed and let this digit vary through $S$. This partitions the eligible numbers into disjoint twelve-element sets. Each is a translate of $39^j S$ for some digit position $j$, counted from the right starting at zero. Exactly $27^b$ numbers are ineligible.

Let $M=\lfloor k/39^b\rfloor$. For each of the sets multiply all its indices by $M$, then take a copy for each shift $s=0,\ldots,M-1$. This gives

```math
r=\frac{M(39^b-27^b)}{12}
```

disjoint copies in the window. Their steps are at least $M$. The product of their fractions has a constant numerator $C\ge (362880 M^7)^r$ over a monic polynomial. Once again every replacement on any labels from the window satisfies $C\le3^k k^{a-p}$.

Choose $b=\lfloor\sqrt{\log k}\rfloor$. Then $39^b=k^{o(1)}$, $M=k^{1-o(1)}$, and $12r/k\to1$. Taking logarithms proves the stronger bound. In particular every representation on $n ≤ k$ labels satisfies $2a-n-p\ge (1/6-o(1))k$. The original product has $a=7r$ and $p=0$, so the limiting constant $7/12$ for these examples is exact.

**Denominators.** Reserve one extra label $Y$ and divide it by the product $F=C/D$ just constructed on the other $k-1$ positions. This is legal at nonnegative starts because $D$ is a product of positive factors there and $C ≠ 0$. For any equivalent raw fraction $P/Q$ one has $CP=YDQ$, with $YD$ monic. Thus $|\mathrm{lc}\thinspace Q|\ge C$. Applying the coefficient bound to $Q$ gives the same asymptotic obstruction for the ordinary denominator degree minus its specialized degree.

## A distinction between arbitrary hits and late hits

There is even a pointwise version for integer targets allowed to depend on the start. In the denominator construction reserve $Y=X$ and place $F=C/D$ on offsets $1,\ldots,k-1$. The function $G=XD/C$ takes a positive integer value $t_x$ at every positive integer multiple $x$ of $C$.

At fixed $k$ there are only finitely many trees. Any tree representing a different rational function agrees with $G$ at only finitely many legal starts, by clearing denominators. Consequently for every sufficiently large multiple $x$ of $C$, **every tree giving the single value $t_x$ at $x$ is equivalent to $G$ as a rational function**. The denominator obstruction therefore applies even to expressions chosen separately for those hits. The targets $t_x$ eventually exceed every constant identity at that width.

This still leaves the cutoff problem open. Here $t_x$ varies with $x$ and grows faster than $x$, so these hits occur far before $t_x d^m-m$. They do not address normalization restricted to late hits or to the first missing identity.
