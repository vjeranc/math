# Every shortest expression for 8,567 uses five different digits

**8,567 requires five digit occurrences, and none can repeat at that length.** This is the sharp case of the [five-digit alphabet theorem](../MinimalAlphabet34578/README.md). It answers a further question from this project. Even when the allowed digits can change from target to target, four distinct digits do not always suffice for a shortest expression.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Natural expression rules](../../Math/Digits/README.md)

With `D` denoting derangement, a witness is

```math
8567 = D(3!)\,(4!+7)+D(5)\,8
     = 265\cdot31 + 44\cdot8.
```

## Why repetition cannot help

Every expression for 8,567 of length at most five must use a digit from each of these disjoint classes.

| Required class | Lean check excluding expressions that omit it |
|---|---|
| {0, 1, 2, 3, 6} | [Test3](Test3.lean) |
| {4, 9} | [Test4](Test4.lean) |
| {5} | [Test5](Test5.lean) |
| {7} | [Test7](Test7.lean) |
| {8} | [Test8](Test8.lean) |

The [checker](Cert.lean) bounds the possible values at costs one and two and checks exclusions at costs three to five. [Soundness](Sound.lean) proves that each successful check rules out every expression missing that class. Five classes and only five positions leave exactly one position per class.

`Proofs.FiveDigits8567.proof` includes the minimum and `shortest_uses_five_distinct_digits`. The theorem establishes 8,567 as a witness without claiming it is the first such integer. Run `lake build Proofs.FiveDigits8567.Proof`.
