# Single-four values, radicals and separations

[`Math.ThreeFours`](../ThreeFours.lean) builds on the [real grammar](../Shared/RealFours.lean). It supplies the common machinery for the [infinite family](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md), [91](../../Proofs/Expressions/Real/MinimumFor91/README.md) and [arbitrary-target reductions](../../Proofs/Expressions/Real/ThreeFoursReduction/README.md).

[The history of three and four fours](History.md) traces the printed problems from Whitworth and Turton to Ball, Eckenstein and OEIS A242465. The [export index](../../Exports/README.md) lists the results that use Schanuel.

## Results

| Result | Import | Theorem in `ThreeFours` |
|---|---|---|
| [Infinitely many gaps](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md) | `Proofs.Expressions.Real.ThreeFoursGaps.Proof` | `infinitely_many_missing` |
| [Lower bound for 91](../../Proofs/Expressions/Real/MinimumFor91/README.md) | `Proofs.Expressions.Real.MinimumFor91.Proof` | `NinetyOne.not_writable_with_three_fours` |
| [Minimum for 91](../../Proofs/Expressions/Real/MinimumFor91/README.md) | `Proofs.Expressions.Real.MinimumFor91.Proof` | `NinetyOne.minimum_fours_eq_four` |
| [First positive gap](../../Proofs/Expressions/Real/FirstGap91/README.md) | `Proofs.Expressions.Real.FirstGap91.Proof` | `NinetyOne.least_positive_gap_for_three_fours` |
| [Arbitrary target](../../Proofs/Expressions/Real/ThreeFoursReduction/README.md) | `Proofs.Expressions.Real.ThreeFoursReduction.Proof` | `writes_three_iff_normal_form` |
| [Certified minima](../../Proofs/Expressions/Real/MinimumTable/README.md) | `Proofs.Expressions.Real.MinimumTable.Proof` | `Batch.Lookup.minimum_of_mem_targets` |

## Reusable lemmas

| Module | What to import it for |
|---|---|
| [Unary](Unary.lean), [Radicals](Radicals.lean) | The structure of a single digit, iterated roots and rational powers |
| [Rational](Rational.lean) | Rational witnesses and their interpretation as real expressions |
| [Last](Last.lean) | `Writes.ending` removes outer roots and signs. For a binary operation it puts the one-four operand first, keeping both orders of division and exponentiation. |
| [TwoDigit](TwoDigit.lean), [Dilation](Dilation.lean), [Translation](Translation.lean) | Project two-four expressions through roots and combine them with a one-four operand |
| [TargetScale](TargetScale.lean) | An integer exponent and an exact rational representative modulo powers of a target |
| [PositiveSplits](PositiveSplits.lean), [DifferenceSplits](DifferenceSplits.lean) | Unique positive sums and the exact exceptions for subtraction |
| [SumOrbits](SumOrbits.lean) | The exceptional exponent pair when the output orbit varies |
| [Family](Family.lean) | Target tests and the Chinese remainder construction for infinitely many gaps |
| [ResidueCharts](ResidueCharts.lean), [ResidueSieve](ResidueSieve.lean) | Rational residues modulo composite numbers, repeated squaring and finite tests for whole families of powers |
| [SquaringOrbits](SquaringOrbits.lean), [SquaringPeriods](SquaringPeriods.lean) | Reachability in a squaring orbit, exact periods and sharpness at the translated target $T-4$ |
| [PanelFilter](PanelFilter.lean) | Correctness of the projected tests in the E3 search and periods of its three moduli |
| [OnePrime](OnePrime.lean) | Integer witnesses for every output residue at every prime up to 265 |
| [QuotientGeometry](QuotientGeometry.lean), [QuotientWitnesses](QuotientWitnesses.lean) | A single obstruction to large denominators for two regions closed under squaring and a witness for each necessary prime |
| [ScalingResidues](ScalingResidues.lean), [DerangementMasks](DerangementMasks.lean) | Products and ratios of possible residues, and the period of the signed derangement sequence |
| [AdditiveCut](AdditiveCut.lean), [AdditiveSieve](AdditiveSieve.lean), [QuotientSieve](QuotientSieve.lean) | Translate the last sum and force its two-four part into a quotient with a positive valuation at 199 |
| [DerangementSieve](DerangementSieve.lean), [Residues](Residues.lean) | Square residues of derangements, consequences of divisibility by 31 and the remaining tests for the infinite family |
| [AlignedSums](AlignedSums.lean), [Cancellation](Cancellation.lean) | Common rational powers of radicals, cancellation and quadratic coordinates for sums |
| [PowerAxes](PowerAxes.lean) | Exclude rational powers of the target when the final operation is exponentiation |
| [Growth](Growth.lean), [Exclusion](Exclusion.lean) | Factorial growth, logarithmic gaps and the possible root depths of derangements |
| [SingleDigit](SingleDigit.lean) | Valuations along iterated pairs of derangements. Both the [table checker](../FourCountBounds/BatchCore.lean) and [91](../../Proofs/Expressions/Real/MinimumFor91/Ray.lean) use these lemmas. |

## Normal forms

[TwoDigit](TwoDigit.lean) tracks a two-four expression through any number of roots. `TwoDigit.Layer P` describes what can appear after squaring. The parameter `P` specifies the allowed rational points.

- `NormalForms.Inner` retains witnesses for the inputs to factorials and derangements. [RationalProjection](RationalProjection.lean) uses them to reconstruct expressions.
- `QDomain.Pair` permits every factorial and derangement input. This larger set suffices for exclusions. `NormalForms.Inner.toPair` forgets the witnesses and `NormalForms.Layer.toFace` lifts that implication to a whole layer.

[NormalForms](NormalForms.lean) lists the possible final operations and predecessor relation. The [reduction for arbitrary positive targets](../../Proofs/Expressions/Real/ThreeFoursReduction/README.md) proves the three equivalences.

## How the exclusions share a proof

Suppose a target $n>1$ admits an integer weight $w$ on positive rationals with $w(xy)=w(x)+w(y)$ and $w(n)=1$. This excludes perfect powers. For example, $w(4)=2w(2)$ is even. [TargetScale](TargetScale.lean) separates $x$ into two coordinates.

```math
x=R(x)n^{w(x)}, \qquad R(x)=x/n^{w(x)}.
```

Two positive rationals have the same representative $R$ exactly when their ratio is a power of $n$ with an integer exponent. That exponent is the difference of the weights. For 91 use $w=v_7$. The [family](Family.lean) admits $w=v_{59}-1000v_2$ because $v_{59}(N(L))=1000L+1$ and $v_2(N(L))=L$.

[PowerAxes](PowerAxes.lean) handles real inputs whose absolute value raised to some rational power gives a positive integer power of $n$. Suppose such an input $z$ is irrational and $az$ is writable with one four, for nonzero rational $a$. At the first squaring depth where $az$ becomes rational, `Axis.odd_share` gives

```math
X=(az)^{2^{j+1}}=n^m a^{2^{j+1}}, \qquad m\text{ odd}.
```

An even $m$ would make the preceding value rational. For 91 this forces $91X$ to be a rational square. For the family it forces $v_{59}(X)$ to be odd. Each proof supplies its own arithmetic obstruction. `AxisExclusion.powers` then rules out both orders of the final power using the same transcendence argument.

A product or quotient can cancel an irrational sum. [`Cancel.to_digits`](AlignedSums.lean) raises all three one-four inputs to their first common rational power and keeps their witnesses. The [91 proof](../../Proofs/Expressions/Real/MinimumFor91/Sharp.lean) uses those witnesses directly. For the [infinite family](../../Proofs/Expressions/Real/ThreeFoursGaps/Separation.lean), `Cancel.to_entries` classifies the very same values by their possible factorial and derangement inputs.

For addition, [`written_quad`](Cancellation.lean) turns a possible irrational split into conditions on the target or on two coordinates obtained by squaring. Each proof supplies its own residue obstruction. [`A₂.arithmetic`](Translation.lean) then handles all five ordered arithmetic cases, including subtraction and both quotients.

## Positive sums up to powers of the target

[PositiveSplits](PositiveSplits.lean) sharpens the [two possible exponent pairs](../Shared/Trees/Carry.lean) for a positive sum. Fix real $x,y>0$ with $x$ writable using one four. For every integer $n ≥ 3$ the equation

```math
xn^a+yn^b=n^k, \qquad a,b,k\in\mathbb Z
```

determines **at most one pair** $(a-k,b-k)$. This is `QDomain.relative_exponents`. At $n=2$ the two pairs $(-1,0)$ and $(0,-1)$ both work for $x=y=\sqrt{4/9}$ and $k=0$.

To see why uniqueness holds, normalize the right side to 1. Two different alignments would force $x$ to be rational and its larger contribution to lie strictly between $1-1/n$ and 1. The fractional possibilities $2/5,4/9,2/3$ miss that interval at every integer shift. For an integer $x$, clearing the powers gives an impossible divisibility. The same divisibility argument works for every rational whose denominator is at most $n$.

[SumOrbits](SumOrbits.lean) lets the output representative vary. Fix positive rationals $x,y$ and a target with a weight as above. Write $S(a)=R(xn^a+y)$.

- If $R(x)\ne R(y)$, `unique_collision` proves that at most one pair $a<b$ has $S(a)=S(b)$ across the entire sequence. `collision_eq_candidate` recovers the only candidate from any prime dividing $n$ and the weight. One must still check that the pair is ordered and that its sums agree up to scaling. The bound is attained for $x=1,y=n+1$ at $a=-1,b=2$.
- If $R(x)=R(y)$, `same_orbit_iff` shows that for $a<b$ the equality holds exactly when $a+b=2(w(y)-w(x))$. This exchanges the summands after scaling.

For $n=91$, $x=1$ and $y=92$, either prime 7 or 13 gives the candidate $(-1,2)$. Indeed $91(91^{-1}+92)=91^2+92=8373$. Both sums have representative 8373. The uniqueness theorem for a positive split of a power concerns the specific output representative 1.

These bounds apply to fixed positive operands. The grammar still admits infinitely many operands and unbounded unary chains.

## Subtraction by moving a term

[DifferenceSplits](DifferenceSplits.lean) uses the same positive-sum argument. For $x,y>0$ the change of coordinates in `FourCost.move_iff` gives

```math
xn^a-yn^b=n^k \iff n^{k-a}+yn^{b-a}=x.
```

The new target is $x$. Dividing through by $x$ gives coefficients $1/x$ and $y/x$, neither of which has to be writable using one four. The [general bound of two](../Shared/Trees/Carry.lean) still applies.

Fix an integer $n ≥ 3$ and suppose either $x$ or $y$ is writable with one four. Define $G_h(q)=1+q+\cdots+q^{h-1}$. Then `QDomain.two_differences_iff` says there are **exactly two** distinct relative pairs $(a-k,b-k)$ if and only if

```math
x=n^rG_{h+1}(n^j),\qquad y=n^sG_h(n^j)
```

for some integers $r,s$ and positive integers $j,h$. In every other case there is at most one pair. This allows arbitrary positive real inputs. Two alignments force both to be rational.

The two ways to split a geometric sum are $G_{h+1}(q)=1+qG_h(q)$ and $G_{h+1}(q)=q^h+G_h(q)$. At base 3, $13=1+3+9$ and $4=1+3$ give

```math
13-4\cdot3=1,\qquad 13\cdot3^{-2}-4\cdot3^{-2}=1.
```

For necessity, eliminating one operand from two splits gives $x=n^r(n^{i+j}-1)/(n^j-1)$ and $y=n^s(n^i-1)/(n^j-1)$ with $i,j>0$. The one-four hypothesis forces $j\mid i$ using the [rational magnitudes](Radicals.lean). For an integer magnitude, cancel the powers of $n$ modulo $n^j-1$. The fractional magnitudes obey the same divisibility condition by the interval and divisibility tests in [PositiveSplits](PositiveSplits.lean). At $n=3$, multiplying $4/9$ by $3^2$ first gives the integer 4.

This counts solutions of the scaling equation. Writing the scaled values in the grammar still requires witnesses at the claimed digit costs.

## One translation for 91 and the infinite family

The bounds on the number of alignments still allow a single solution. To exclude even that solution, [`high_quotient`](AdditiveCut.lean) starts with the rational split $|x+y|=T$, where $x$ is writable with one four, $y$ is in the two-four projection and $T=n^{2^k}$. [`move_atom`](ResidueCharts.lean) moves the signed operand across the equality. For some $z$ equal to $x$ or $-x$,

```math
|y|=|T+z|,\qquad |u|=|T+z|^{2^s}.
```

Here $u$ is a two-four value before the last $s$ square roots. The same equation covers both orders of subtraction. The target $T$ ranges over the union of two squaring orbits, one starting at 91 and one starting at the common residue of the family. Each chart proves closure in its own modulus. For the inner depth $s$, a repeated square at indices $j$ and $j+12$ certifies every later index. Lean proves the repetition once for the whole ring and uses [a backward test](#meeting-at-the-start-of-the-cycle) for the repeating part.

1. [`Sieve.remaining`](AdditiveSieve.lean) rules out a literal, factorial, sum, product or power. Its chart uses $4,11,13,19,31,37,43,61$ as coprime factors. The two orbits together give 26 target residues. The inner check uses $j=2$.
2. [`Der.excludes`](DerangementSieve.lean) rules out a derangement using a separate certificate for each target set. A nontrivial square derangement must be 9 modulo 16. The same proof of this restriction serves both certificates.
3. For $|u|=X/Y$, the [quotient chart](QuotientSieve.lean) uses $2,7,31,61,73,127,131,97$ and $j=5$. If $Y$ is nonzero modulo 31 the certificate finds $c$ with $Yc=g$. The idempotent $g$ is zero on the prime factors of 854 or of 1834, respectively, and one on all other factors of the chart modulus. Then $Xc=g|u|$ would have two incompatible labels. Thus $Y$ vanishes modulo 31, and [`Growth.high`](Residues.lean) gives $v_{199}(Y)>0$ for this one-four denominator.
4. [`QuotientGeometry.excludes`](QuotientGeometry.lean) now rules out that last quotient for both proofs. It works for all $k,s$ and every target in either of the regions described below.

## Why these primes work

### What a single prime can see

For **every prime** $p ≤ 265$ and every residue $r$, [`OnePrime.onto`](OnePrime.lean) constructs an integer congruent to $r$ using two fours. It suffices to add two signed one-four integers, each obtained from one of eleven seeds by at most four applications of the derangement operation $D$. Lean checks coverage and lifts each modular calculation to an actual expression. Adding a sufficiently large one-four factorial divisible by $p$ gives [`OnePrime.unbounded`](OnePrime.lean).

```math
\forall L\ \exists n>L,\qquad \mathrm{Writes}(3,n)\ \land\ n\equiv r\pmod p.
```

For example, even for the missing number 91 each prime separately sees arbitrarily large possible outputs congruent to 91. The witness may change with the prime. A joint modulus forces the **same expression** to supply every coordinate. A test on an internal operand can also impose constraints invisible in the final residue.

### Exact periods of the two remaining charts

Write $S(x)=x^2$. For a prime $q$ and $d>0$, [`wrap_prime_iff`](SquaringOrbits.lean) proves

```math
S^{j+d}=S^j\text{ on }\mathbb F_q
\quad\Longleftrightarrow\quad q-1\mid 2^j(2^d-1).
```

Zero is fixed. For nonzero residues, sufficiency follows from Fermat's theorem and necessity by taking a generator of the multiplicative group. The Chinese remainder theorem combines all prime factors. A factor 4 needs one initial squaring, after which every residue is 0 or 1.

Let $E$ be the least common multiple of the orders of the component unit groups. Writing $E=2^a b$ with $b$ odd, the exact condition becomes $j ≥ a$ and $\mathrm{ord}_b(2)\mid d$. This gives a way to choose prime factors for an intended window. For period 12 the odd part of each $q-1$ must divide $4095=2^{12}-1$. The residue tests still have to separate the two sides of the equation.

| Chart | $E$ | Least start $j$ | Least period $d$ | Distinct points before the first repeat at $T-4$ |
|---|---|---|---|---|
| [Additive](AdditiveSieve.lean) | $2^2\cdot315$ | 2 | 12 | 14 |
| [Quotient](QuotientSieve.lean) | $2^5\cdot4095$ | 5 | 12 | 17 |

The same bounds are sharp for one actual input to each chart. For **both** $T=91$ and $T=N(L)$, [`additive_shift_iff` and `quotient_shift_iff`](SquaringPeriods.lean) prove that $S^{j+d}(T-4)=S^j(T-4)$ holds exactly for the starts and positive periods specified above. For instance, $91-4=87$ has orders 96 and 130 modulo 97 and 131. Their least common multiple $6240=2^5\cdot195$ already forces the full quotient window. This sharpness concerns equality of residues. Checking a coarser property can take less work.

### Meeting at the start of the cycle

Suppose $S^{a+d}(x)=S^a(x)$ with $d>0$. A candidate $y$ occurs somewhere on the forward orbit of $x$ exactly when one of the following holds.

1. $y=S^i(x)$ for some $i<a$.
2. $S^d(y)=y$ and $S^j(y)=S^a(x)$ for some $j<d$.

In the second case the two points lie on the same cycle. Advancing $d-j$ more times from $S^a(x)$ reaches $y$. This is [`reaches_iff`](SquaringOrbits.lean). The companion result `hits_iff` works with any set of candidates, including a union of sums, products, quotients and powers.

The Lean proofs generate two lists of keys and propose a Boolean function that separates them. The kernel checks the function on the required inputs. On the target side it suffices to check through the first position of the cycle. On the candidate side only a possible periodic point needs a full scan. Since the keys identify opposite signs, [`backward`](SquaringOrbits.lean) conservatively allows $S^{12}(y)=y$ or $S^{12}(y)=-y$.

| Chart | Target positions per start, before and after | Forward label checks, before and after | Candidate entries requiring the periodic test to continue |
|---|---|---|---|
| Additive | 14 → 3 | 77,168 → 16,536 | 3,331 of 21,488 |
| Quotient | 17 → 6 | 419,016 → 147,888 | 702 of 55,932 |

These are sizes of the checks, including both signs and the two quotient projections. The additive candidate count includes literals, factorials, pairs and integral powers. Fractional exponents have a separate test. Raising $y$ to the denominator $e\in\lbrace 3,5,9\rbrace$ commutes with squaring, so the possible numerator values move forward by the same number of steps. For quotients, the choice $g^2=g$ ensures $S^i(gx)=gS^i(x)$ even when $g$ is a nonunit.

The C++ search uses the same orbit identity with different moduli. It indexes the periodic candidates before scanning a batch of targets. [`Panel.filtered_scan_iff`](PanelFilter.lean) proves that a filter may overestimate this index and the fractional-power possibilities if every positive is checked exactly. [`Panel.windows`](PanelFilter.lean) proves that the three search panels have valid $(a,d)$ equal to $(2,36),(2,36),(5,12)$. Lean constructs and checks its own certificates independently of the C++ implementation.

### Avoiding the depth table for large denominators

Let $B=|T+z|>0$ with $z$ a signed rational one-four value. Suppose $B^{2^s}=X/Y$ with $X,Y$ positive rational one-four values and $v_{199}(Y)>0$. Then $v_{199}(X)\ge v_{199}(Y)$. [`HSet.normal`](Residues.lean) places both operands on orbits starting at factorials and advancing by $H(t)=D(D(t))$.

For a large even $t$ on such an orbit, [`Cancel.multiplier`](Unary.lean) gives $H(t)=tw$. Whenever $2q\mid t$,

```math
w\equiv u_q(u_q+1)\pmod q,\qquad u_q=D(2q-1)\bmod q.
```

The multiplier is even. At $q=7,11,13,23$ its residues are $2,0,-1,6$ respectively. These facts persist in a useful form under multiplication.

- **Same factorial seed.** The ratio is a product of consecutive multipliers or its reciprocal. An empty product gives $B=1$. A nonempty product vanishes modulo 2 and 11, is nonzero modulo 7 and has fourth power 1 modulo 13. The reciprocal case would give $0=1$ modulo 11.
- **Different seeds.** Valuation orders the seeds. Their spacing forces the larger factorial divided by the smaller to vanish modulo both 13 and 23. The multiplier on the smaller side stays invertible at those primes, so $B$ would vanish at both.

Why does the fourth-power condition descend to $B$ at every depth? If $q-1=ed$ with $d$ odd, [`dyadic_subgroup`](QuotientGeometry.lean) proves

```math
(x^{2^s})^e=1\quad\Longleftrightarrow\quad x^e=1\quad\text{in }\mathbb F_q.
```

Indeed the order of $x^e$ must divide both $d$ and $2^s$. At 13 we have $12=4\cdot3$. The earlier choices $78=26\cdot3$ at 79 and $130=10\cdot13$ at 131 used the same principle. The smaller primes suffice together for this branch.

[The proof](QuotientGeometry.lean) checks a single list of **35 one-four magnitudes** modulo $2\cdot7\cdot11\cdot13\cdot23=46046$, with both signs. The resulting implications about $z$ exclude the conditions above for any $T$ in either region.

- `OddTarget` consists of odd $T$ with $T\not\equiv0,\pm1\pmod{11}$, $T\equiv0\pmod{13}$ and $T\equiv\pm1\pmod{23}$. It contains 91 and is closed under squaring.
- `EvenTarget` consists of even $T\equiv1\pmod{23}$ whose residues modulo $(7,13,11)$ have the form $(2,9,r)$ with $r\in\lbrace 5,9\rbrace$ or $(4,3,r)$ with $r\in\lbrace 3,4\rbrace$. Squaring exchanges the two forms. For $L>0$, $N(L)$ starts at $(2,9,5)$.

For example, in the odd region an even $B$ vanishing modulo 11 forces $z$ to be odd and $z\not\equiv0,\pm1\pmod{11}$. The one-four check then gives $z^4\ne1$ modulo 13. Since $13\mid T$, this also gives $B^4\ne1$ there.

The region theorem excludes this quotient branch only. The full proofs still use the earlier finite tests, including their separate derangement certificates.

### Can any of the five primes be dropped?

Let $M=46046$. [`avoids`](QuotientGeometry.lean) separates translated targets from the residues still compatible with the multiplier conditions. [`no_proper_projection`](QuotientWitnesses.lean) proves that for any $L>0$, **no predicate** on residues modulo a proper divisor of $M$ can make this same separation for 91 and $N(L)$ together.

Each row below gives a genuine translation $a$ and a competing residue $b$ with $a\equiv b\pmod{M/q}$. In the first three rows, $b$ meets the necessary conditions for a nonempty product of multipliers. In the last two it vanishes modulo 13 and 23.

| Omitted prime $q$ | Translation $a$ | $a\bmod M$ | Competing $b$ |
|---|---|---|---|
| 2 | $91^8-720$ | 20119 | 43142 |
| 7 | $N(L)^8-4$ | 1078 | 7656 |
| 11 | $91-1$ | 90 | 29392 |
| 13 | $91+1$ | 92 | 7176 |
| 23 | $91+0$ | 91 | 2093 |

For example, $90$ is even, nonzero modulo 7 and has fourth power 1 modulo 13. Only the test modulo 11 distinguishes it from the candidate 29392. The translation by 720 is legal since $3=\sqrt{D(4)}$ and $720=(3!)!$.

This proves minimality under divisibility for these two sets of residues. The competing points need only satisfy the local conditions. A stronger condition on actual quotients or another choice of primes could lead to a smaller certificate.

## Additional geometric results

- [ValuationRays](ValuationRays.lean) describes the exact set of triples of prime exponents at 199, 59 and 2 for positive rational one-four values. It is a union of vertical lattice rays. Every point has an integer witness. The same three coordinates do not determine the coordinates of a sum.
- [DepthGeometry](DepthGeometry.lean) recovers both root depths from a fixed scaling equation under the target test and nonunit hypotheses. It exhibits a collision at the unit.
- [Profile](Profile.lean) proves a common direction identity and a bound on the difference of slopes for the multiplicative cases.
