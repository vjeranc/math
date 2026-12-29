# Collatz paths and step counts

[Import `Proofs.Collatz`](../Collatz.lean) for all six results. Five use the same [staircase construction](../../Math/Shared/CollatzStaircase/README.md). The last concerns the ordinary Collatz map.

## Relaxed paths

At an even input we may halve or apply $3x+1$. The direction of the path matters.

- [To 1](RelaxedToOne/README.md). Every positive integer can reach 1.
- [Rational Dyck paths](RationalDyck/README.md). Every positive start can reach every positive target coprime to 3 along a path strictly above its diagonal, with arbitrarily large coprime step counts.
- [From 1 · A125731](RelaxedFromOne/README.md). Exactly the positive integers coprime to 3 can be reached from 1. This proof reuses the path construction in the first result.

## Generating odd numbers

Start with 1, send $m$ to $2m+1$, and divide by 3 when divisible. The [change of coordinates](../../Math/Collatz/README.md#one-certificate-for-both-signs) relates this question to the other sign of the staircase walk.

- [Odd generation · A109732](OddGeneration/README.md). Every positive odd integer appears.
- [Powers of two plus one · A261414](PowersOfTwoPlusOne/README.md). In particular $2^n+1$ appears for every positive $n$.

## Ordinary Collatz paths

[Halving count · A166549](HalvingCount/README.md) proves Barbera’s formula for the number of halvings from an odd start **assuming the trajectory reaches 1**. Whether every ordinary trajectory reaches 1 remains open.
