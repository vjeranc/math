# Ordered forests

Import [`Math.Forests`](../Forests.lean) for the full library. It has one tree type, `Forests.Tree`, with constructor `node` taking a list of children. A `Forests.Forest` is a list of these trees. Adding an auxiliary root lets a theorem about trees apply to a whole forest. The size of the forest excludes that root.

## Shared operations

| Module | Contents |
|---|---|
| [Tree](Tree.lean) | Conjugation `rList`, transpose `tList`, their involution laws, size preservation and the transpose rules for a leading leaf and a single root |
| [Operations](Operations.lean) | Family notation `RForest` and `T` for the same maps, `M = T ∘ R`, iterates, the bar product, paths and leaf runs |
| [Prim](Prim.lean) | Donaghey’s reduction, idempotence and commutation with both involutions |
| [Mirror](Mirror.lean) | Recursive generation of mirror-symmetric forests and equivalence to invariance under conjugation |
| [Suspension](Suspension.lean) | An injective operation relating three steps of `W = R ∘ T` after suspension to two steps before it |

## Fixed forests and the A-orbit

| Module | Contents |
|---|---|
| [Orbits](Orbits.lean) | Primitive pairs, restrictions on the ends of a fixed forest and the proof that both orientations are symmetric |
| [Fixed](Fixed.lean) | Equivalence of the RTRT equation, commutation, the second iterate of M and the two symmetry tests |
| [Lifts](Lifts.lean) | Which expansions of a reduced forest are fixed, including a counterexample to testing the reduction alone |
| [AOrbit](AOrbit.lean) | The sequence `Tree.A`, its size and the exclusion of consecutive returns from index 2 on |
| [PaddedCore](PaddedCore.lean) | Conditions on the middle tree, the inverse construction and sizes |
| [Descent](Descent.lean) | Extraction of an A-orbit return and reconstruction of the middle tree |

See [Fixed RTRT](../../OpenProblems/FixedRTRT/README.md) for the classification problem. The library imports no proof or open-problem module.

## Composition families and other iterates

[Compositions](Compositions.lean) describes positive compositions using cut words. [Families](Families.lean), [Corrections](Corrections.lean) and [Phases](Phases.lean) track how M acts on the A, B, C, F, G, J and K families. [Separation](Separation.lean) distinguishes F and G from the first three families. Here `Families.A` takes a composition, whereas the orbit `Tree.A` takes a natural number.

[Parity](Parity.lean) proves that a nonempty forest fixed by an odd iterate satisfies `2 × leafCount = forestSize + 1`. Its size must therefore be odd.

```lean
import Math.Forests

#check Forests.Tree.fixed_iff_iterate
#check Forests.Tree.core_of_descent
#check Forests.Families.fixed_leaf_count_of_odd
```

These modules share the [GPL-3.0-only license](../../OpenProblems/FixedRTRT/LICENSE) of the original fixed-rtrt project. See the [research notes](../../OpenProblems/FixedRTRT/Notes.md) for provenance and references.
