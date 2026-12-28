# External proof exports

We use one external Lean proof export beyond the [pinned Lake dependencies](../lake-manifest.json). [Complex Schanuel](Schanuel/README.md) supplies a transcendence theorem for real powers. The [Schanuel directory](Schanuel/) contains the source links, checksum, download script and kernel replay. The large archive and compiled module stay under `.lake/`.

## Which results use it?

The table follows the declarations referenced by each public `proof` theorem. It includes indirect uses through other proofs. The two columns refer to the lemmas [`Schanuel.transcendental_rpow` and `Schanuel.scaled_tower`](../Math/ThreeFours/Radicals.lean). They handle powers of the following forms under the algebraicity and nondegeneracy hypotheses in the lemmas.

```math
b^c \qquad\text{and}\qquad a^{q b^c}
```

<!-- usage -->
| Result | Single power | Nested power |
|---|---|---|
| [FirstHundred](../Proofs/FirstHundred/README.md) | Yes | Yes |
| [MinimumTable](../Proofs/MinimumTable/README.md) | Yes | Yes |
| [NinetyOne](../Proofs/NinetyOne/README.md) | Yes | Yes |
| [NinetyOneGrammars](../Proofs/NinetyOneGrammars/README.md) | Yes | Yes |
| [ThreeDigits284](../Proofs/ThreeDigits284/README.md) | Yes | No |
| [ThreeFoursNonUniversal](../Proofs/ThreeFoursNonUniversal/README.md) | Yes | Yes |
| [ThreeFoursReduction](../Proofs/ThreeFoursReduction/README.md) | Yes | No |
<!-- usage -->

For [91](../Proofs/NinetyOne/README.md), the lower bound uses the nested-power lemma. The explicit expression for 91 needs neither lemma. The [minimum table](../Proofs/MinimumTable/README.md) inherits that dependence through its entry for 91. Its separate batch of 2,763 cost-three results uses only the single-power argument.

The [library](../Math/README.md) takes Schanuel as an explicit hypothesis where needed. All [open problems](../OpenProblems/) and all standalone statements build without the export.

## Checking the index

After the [root build](../README.md#checking-the-proofs), run `lake env lean Exports/Usage.lean`. The [checker](Usage.lean) traverses the Lean declarations referenced in types and proof terms. It fails if the rows above are stale or if a project declaration starts using a second declaration from the replayed module. It prints the expected table on a mismatch. The normal [check script](../check.sh) includes this test.

The adapted Knuth and Collatz sources are ordinary Lean files compiled in this project. Their [provenance](../Math/Knuth/README.md) and [attribution](../Math/Collatz/README.md) are separate from binary proof exports.
