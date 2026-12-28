# Complex Schanuel

| Item | Pinned input |
|---|---|
| Theorem | [`OAI.NumberTheory.Transcendence.schanuel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) |
| Source commit | [OpenAI, `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) |
| Verification archive | [Andrew V. Sutherland, MIT](https://math.mit.edu/~drew/schanuel/) |
| Solution export | [Schanuel.solution.ndjson.zst](https://math.mit.edu/~drew/schanuel/exports/Schanuel.solution.ndjson.zst) |
| SHA-256 after decompression | `b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556` |
| Environment | [Lean 4.34.1](../../lean-toolchain) and [Mathlib at d13f23b7](../../lake-manifest.json) |

For complex numbers $z_1,\ldots,z_n$ linearly independent over $\mathbb Q$, the theorem gives

```math
\operatorname{trdeg}_{\mathbb Q}\,\mathbb Q(z_1,\ldots,z_n,e^{z_1},\ldots,e^{z_n})\ge n.
```

The [library formulation](../../Math/ThreeFours/Radicals.lean) is `ThreeFours.Schanuel`. It is a proposition. For example, the [91 reduction](../../Proofs/Expressions/Real/MinimumFor91/Reduction91.lean) supplies the replayed proof when invoking lemmas that assume the proposition.

## Reproduce the import

From the repository root, run

```sh
lake exe cache get
./Exports/Schanuel/prepare.sh
```

[prepare.sh](prepare.sh) verifies the uncompressed export against the pinned digest. [ReplaySchanuel](ReplaySchanuel.lean) starts with the pinned Mathlib environment, skips existing declarations and asks Lean’s kernel to check the additional declarations. It rejects unexpected axioms. The resulting `VerifiedSchanuel.olean` is reused when the inputs and compiled file match the cached hashes.

```lean
import VerifiedSchanuel
import Math.ThreeFours.Radicals

example : ThreeFours.Schanuel := OAI.NumberTheory.Transcendence.schanuel
#print axioms OAI.NumberTheory.Transcendence.schanuel
```

The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [dependency table](../README.md) for all affected results.
