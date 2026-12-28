# Fixed ordered forests

**Open problem.** Classify the ordered forests for which conjugation `R` and transpose `T` commute, equivalently `RTRT(f) = f`.

[Classification.lean](M2/Classification.lean) proves `conditional_classification` for primitive trees under the hypothesis [`NoReturn`](M2/AOrbit.lean). Starting from the empty forest, set `A(n+1) = R(T(A(n))) ++ [leaf]`. The missing step is to show that `R(A(n)) = A(n)` never holds for `n ≥ 5`. The formal proof rules out consecutive returns from index 2 onward, which still allows isolated returns.

The original [project notes](README.md) describe the other proofs, [gallery](docs/primitive-rt-gallery.html) and [enumeration programs](scripts/). This directory is a separate [GPL-3.0-only](LICENSE) Lake project. Run `lake build` here with Lean 4.28.0 to check `M2`, `M3` and `Parity`. Some finite checks use `native_decide`.
