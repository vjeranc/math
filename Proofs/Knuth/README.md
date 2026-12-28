# Knuth’s factorial and square root problem

[Import `Proofs.Knuth`](../Knuth.lean) for all three results. The [library guide](../../Math/Knuth/README.md) gives the operation rules and the correspondence between real and integer square roots.

1. [From 4](FromFour/README.md). Knuth’s starting value reaches every positive integer. The proof also gives the integer version used in the next two results.
2. [From 3](FromThree/README.md). The path begins with $3!=6$. A finite path from 6 to 4 lets us reuse the first theorem.
3. [All starting values](UniversalStarts/README.md). Repeated integer square roots take any start at least 9 into the range 3 through 8. Each of those six starts reaches 4, while 0, 1 and 2 can never leave their set.

```lean
import Proofs.Knuth

#check Knuth.reachable_from_four
#check Knuth.reachable_from_three
#check Knuth.universal_start_iff
```
