# Fixed RTRT research notes

These notes preserve the motivation and computational observations from the
original fixed-rtrt project. For current definitions, theorems and build
instructions see the [problem guide](README.md) and [library](../../Math/Forests/README.md).

## Introduction

I encountered the problem in TAoCP Volume 4 §7.2.1.6, Ex. 17. and the solution
had an open question about classifying all of the families. I naively thought
it might be a short computational experiment.

## Conjugation, transpose and reduction

The problem asks which ordered forests satisfy `RTRT f = f`, equivalently
`RT f = TR f`. Donaghey’s squeeze, implemented by `prim`, contracts unary
nesting and removes interior leaf siblings. Horizontal repetitions of non-leaf
primitive blocks remain part of the reduced forest.

The operators used below are Knuth's conjugation `R` and transpose `T`. The
conjugate `R` reverses forest order and recursively reverses child order inside
each tree. The transpose `T` is the tree/forest transpose determined by
`empty^T = empty` and `(S(A) B)^T = S(B^T) A^T`, where `S(A)` is the tree with
child forest `A` and `B` is the remaining forest. Both `R` and `T` are
involutions, and this repository writes `M = T R`.

## The second iterate

The [reduction](../../Math/Forests/Prim.lean) commutes with R and T.
The proof of [symmetry](../../Math/Forests/Fixed.lean) also shows that a fixed
forest and its transpose must both be R-fixed. This lets the programs begin
with R-fixed candidates instead of enumerating all Catalan objects.

The computations in the original project found nonempty primitive solutions
at 1, 2, 5 and 14 nodes and none at 42. The [A-orbit](../../Math/Forests/AOrbit.lean)
makes it possible to search one forest at each index, without enumerating
all primitive forests. Its size increases by one at every step. The difficulty
is proving that mirror symmetry never returns after step 4.

## The third iterate

For the [A, B and C families](../../Math/Forests/Families.lean), applying M
three times conjugates the indexing composition. Conjugation is involutive,
so six applications return the original forest. This is the connection with
Shapiro’s *The Cycle of Six*. The initial work predates the
[MathOverflow discussion](https://mathoverflow.net/questions/510199/two-involutions-on-ordered-tree-forests-and-full-classification-of-fixed-set).

The [other families](../../Math/Forests/Phases.lean) also have explicit
formulas. A single family may have many primitive representatives.
Reduction removes unary nesting and interior leaves while retaining
repeated non-leaf blocks. Counting reduced forests therefore differs from
counting named families.

The original project used a second forest representation for compositions.
The shared library now uses the same trees and operations for every iterate.
The composition-indexed A family here is distinct from the A-orbit in the
second-iterate problem.

## Higher iterates

Experiments with the fifth iterate suggested similarities to the second.
For larger prime periods, searches that found no examples left open whether
such periods occur. One general restriction follows from the
[leaf-count argument](../../Math/Forests/Parity.lean). A nonempty fixed
forest of an odd iterate must have odd size.

`primitive_mk_cuda` enumerates all primitive forests of a node size and checks
the general equation `M^k f = f` without the `R`-fixed shortcut used by the
specialized `primitive_rtrt_*` tools. Its counts are counts of primitive normal
forms. For example, if a known family has several reduced representatives at
larger node counts, the script reports those representatives; it does not try
to identify or collapse them as instances of one formula.

Examples:

```sh
make primitive_mk_cuda
./primitive_mk_cuda --k 2 --from 1 --to 17
```

The output reports primitive candidates, points fixed by `M^k`, orbit counts,
and the exact-period-`k` subset.

## Formalization methods

In addition to describing the proof sketch to Codex/ChatGPT Pro, Aristotle from
Harmonic was also used successfully to simplify or discover proofs, although
the tool could not handle structural arguments as easily as Codex (unary
nesting and leaf runs are easy to capture into an integer parameter in 1 step,
yet the Aristotle tool might unwrap the structure leaf by leaf or descent by
descent, creating an illusion of infinite descent).

## Knuth's exercises

The relevant TAoCP Volume 4, section 7.2.1.6 exercises are:

16. If `F` and `G` are forests, let `FG` be the forest obtained by placing the
    trees of `F` to the left of the trees of `G`; also let
    `F | G = (G^T F^T)^T`. Give an intuitive explanation of the operator `|`,
    and prove that it is associative. Answer:

    The point of `|` is to give ordinary concatenation a second coordinate
    system. Transpose changes which decomposition of a forest is easy to see:
    direct concatenation `FG` is the visible left-to-right product before
    applying `T`, while `F | G` is the product that is visible after applying
    `T`.  The reversed order in `(G^T F^T)^T` is exactly what makes transpose
    turn `|` back into plain concatenation:

    ```text
    (F | G)^T = G^T F^T.
    ```

    This is why the operator is useful in formulas for fixed families. It lets
    us assemble pieces in the transposed picture, then return to the original
    forest notation without carrying a large outer `T` through every formula.
    Concretely, expressions of the form `T(G^T F^T)` become `F | G`, and rules
    such as `F | L_n = S(F) L_{n-1}` turn a transpose-and-concatenate operation
    into a local forest construction. This is what keeps the ABCFGJK family
    formulas readable.

    Algebraically, `|` is just the product transported across the involution
    `T`, so associativity follows from involutivity of `T` and associativity of
    forest concatenation:

    ```text
    (F | G) | H = (H^T (F | G)^T)^T
                = (H^T G^T F^T)^T
                = F | (G | H).
    ```

17. Characterize all unlabeled forests `F` such that `F^{RT} = F^{TR}`. See
    exercise 14.

18. Two forests are said to be cognate if one can be obtained from the other by
    repeated operations of taking the conjugate and/or the transpose. The
    examples in exercises 11 and 12 show that all forests on 4 nodes belong to
    one of three cognate classes. Study the set of all forests with 15 nodes.
    How many equivalence classes of cognate forests do they form? What is the
    largest class? What is the smallest class? What is the size of the class
    containing `(2)`?

## Investigations

I've tried finding monotone quantities or different representations but none of
them can deal with the iterated equation and are equivalent to the equation on
ordered forests. Some quantities are 0 for n=0,1,2,4 and non-zero for others,
but no proof found that they never become 0 for higher `n`.

I also have raw formalization attempts in non-primitive forms that keep integer
parameterization of infinite families and discover their structure but it's
4k+ lines of Lean that I did not want to include in the project. Using `prim`
allows for simpler proofs and removes the unary-nesting and leaf-run integer
parameters. It may also collapse much of the M3 composition bookkeeping, but
that is separate from proving that every reduced M3 family is finite or
unparameterized.

Although, both approaches encounter the iterated equations so at least this
increases confidence that the equation is not an artifact of the proof method.

## License

This project is licensed under the GNU General Public License, version 3 only.
See the `LICENSE` file for details.

## References

[1] R. Donaghey, “Automorphisms on Catalan trees and bracketings,” J. Combin. Theory Ser. B 29 (1980), no. 1, 75–90. https://doi.org/10.1016/0095-8956(80)90045-3

[2] L. W. Shapiro, “The cycle of six,” Fibonacci Quart. 17 (1979), no. 3, 253–259. https://www.fq.math.ca/Scanned/17-3/shapiro.pdf

[3] D. E. Knuth, The Art of Computer Programming, Volume 4, Fascicle 4: Generating All Trees--History of Combinatorial Generation, Addison-Wesley, 2006, §7.2.1.6, Ex. 17.
