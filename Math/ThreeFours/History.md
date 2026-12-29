# How 91 entered the four fours puzzle

In May 1912 W. W. Rouse Ball reported that a construction with **three** fours reached “every number from 1 to 100 except 91.” He needed that interval for a puzzle about **four** fours. [Ball, *The Mathematical Gazette* 6, no. 98, p. 290](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/290/mode/1up)

## The earlier puzzles

**1880.** W. A. Whitworth asked for the integers from 1 to 140 using four nines, then for the same run using four fours. He allowed algebraic symbols and decimal points. The [bibliography of Tattersall and McMurran](https://api.crossref.org/works/10.1080/07468342.2024.2406725) traces question 6487 to *The Educational Times* 33, no. 234 (1880), p. 264. The 1905 reprint gives both questions but prints solutions for the nines only. [Tattersall and McMurran, *Evolution of the Four Fours Problem*](https://doi.org/10.1080/07468342.2024.2406725) · [*Mathematical Questions and Solutions*, new series VII, p. 43](https://archive.org/download/mathematicalque47unkngoog/mathematicalque47unkngoog.pdf#page=49)

**1881–82.** A correspondent signing as Cupidus Scientiæ described a puzzle someone had shown them. They could make 1 through 20 with exactly four fours, except for 19. The replies show how quickly the answer depended on what counted as a symbol. [*Knowledge*, 30 December 1881, p. 184, item 151](https://archive.org/details/sim_knowledge-a-monthly-record-of-science_1881-12-30_1_9/page/184/mode/1up)

- H. Snell gave $4!-4-4/4=19$. The editor objected to both the factorial and the use of $.4$ in proposed solutions. [6 January 1882, p. 209, item 178](https://archive.org/details/sim_knowledge-a-monthly-record-of-science_1882-01-06_1_10/page/209/mode/1up)
- E. Clarkson and F. G. Hooton gave $(4+4-.4)/.4=19$. The editor now accepted the decimal point on the grounds that using $44$ to make 11 already relied on decimal place value. [13 January 1882, p. 229, item 184](https://archive.org/details/sim_knowledge-a-monthly-record-of-science_1882-01-13_1_11/page/229/mode/1up)

**1892.** An editorial note in the 1905 reprint credits Major W. H. Turton with a **three fours** problem covering the numbers through 200. It dates his published solution to January 1892 in the *Royal Engineer Journal*. Tattersall and McMurran list Turton’s *A Mathematical Puzzle*, vol. 23, no. 245, p. 13. J. S. Mackay reproduced the editorial note in 1913. The reprint records the range but gives no rules for the three-fours problem. [1905, p. 46](https://archive.org/download/mathematicalque47unkngoog/mathematicalque47unkngoog.pdf#page=52) · [Mackay, *Whewell’s Puzzle*, postscript, p. 136](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D1FF0003A1281DB1D0558BC2346AF944/S1757748900001067a.pdf/div-class-title-whewell-s-puzzle-div.pdf#page=2)

## Ball and Eckenstein’s construction

In 1911 Ball contrasted a version with arbitrary exponents and a version he credited to G. N. Watson. Watson allowed factorials and subfactorials, with square roots free and other nontrivial exponents written using fours. Both versions used four fours. [Ball, *Mathematical Recreations and Essays*, fifth edition, p. 14](https://archive.org/details/mathematicalrecr00ball_0/page/n38/mode/1up)

Ball’s 1912 article credits **Oscar Eckenstein** with extending the construction. Ball allowed arithmetic, simple and recurring decimals, repeated square roots, factorials, subfactorials and powers with exponents made from fours. He considered $44$ and $444$ legitimate, though he said he did without them in the main construction. [*Four Fours. Some Arithmetical Puzzles*, pp. 289](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/289/mode/1up) [and 290](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/290/mode/1up)

The key was to combine lists of values costing one or two fours. Write $D$ for the subfactorial. A single four buys $720$, since $D(4)=9$, $\sqrt9=3$, $3!=6$ and $6!=720$. Adding and subtracting the three-four values through 100 therefore covers 620 through 820 with four fours, apart from $720-91=629$ and $720+91=811$. Ball supplied both separately and reported four-four coverage through **873**. [Ball, p. 290](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/290/mode/1up)

The *Errata et Addenda* bound into the 1911 volume are dated **September 1912**. They repeat the three-four exception and extend four-four coverage with subfactorials through **877**. The seven gaps through 1,000 are **878, 881, 893, 917, 943, 946 and 947**. In the version without subfactorials, the first gap Ball reported was **113**, again with four fours. [Addenda, p. 1](https://archive.org/details/mathematicalrecr00ball_0/page/n21/mode/1up) · [p. 3](https://archive.org/details/mathematicalrecr00ball_0/page/n23/mode/1up) · [date on p. 4](https://archive.org/details/mathematicalrecr00ball_0/page/n24/mode/1up)

## What changes with the rules

H. E. Dudeney recalled publishing the four fours puzzle in 1899 and subsequently finding it in *Knowledge*. In *Modern Puzzles* he explicitly called **113** impossible with four fours under a list of operations omitting subfactorials and general powers. He recommended keeping lists for one, two and three fours, then challenged readers to make **64 with two fours**. [Dudeney, *Modern Puzzles*, no. 58, pp. 23–24](https://dbooks.bodleian.ox.ac.uk/books/PDFs/504097781.pdf#page=28)

In 1955 D. G. King-Hele showed how to reach every positive integer with three fours if logarithms are free. Let $R_n(4)$ stand for a four under $n$ successive square roots. The index counts root signs. Expanding them leaves exactly three fours in

```math
\frac{\log\bigl(\log 4/\log R_n(4)\bigr)}{\log\sqrt4}=n.
```

The inner ratio is $2^n$. Thus the choice of unary operations alone can decide universality. [King-Hele, *The four 4’s problem*, note 2509, p. 135](https://archive.org/details/sim_mathematical-gazette_1955-05_39_328/page/135/mode/1up)

## Three fours in the OEIS

In 2014 Arkadiusz Wesolowski submitted [A242465](https://oeis.org/A242465), which fixes three fours and asks for the least number of mathematical symbols and operators needed to write each integer. His September 2021 [comment](https://github.com/oeis/oeisdata/blob/main/seq/A242/A242465.seq) points to Ball’s constructions through 90. The [one-four problem](../Knuth/README.md) cited in another comment allows the floor function.

## What the Lean proofs establish

This project uses a [real-valued grammar](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md#rules) inspired by Ball’s subfactorial version. It allows $44$ and $444$, charges for both operands of powers, specifies their real domains and omits logarithms and floor. Expressions can have arbitrary finite depth and irrational intermediate values.

- The [first hundred](../../Proofs/Expressions/Real/FirstGap91/README.md) include 99 certified three-four witnesses. The [lower bound for 91](../../Proofs/Expressions/Real/MinimumFor91/README.md) rules out every three-four expression in this grammar. Four suffice since $4/(0.\overline4-0.4)+D(\sqrt4)=91$.
- The [infinite family](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md) gives arbitrarily large positive integers missing with three fours.
- The [four-four coverage proof](../../Proofs/Expressions/Real/IntervalCoverage/README.md) certifies the interval through 877. Five fours suffice for each of the seven later gaps. Whether four suffice for any of them remains open here.
