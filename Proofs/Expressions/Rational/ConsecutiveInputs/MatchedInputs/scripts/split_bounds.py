"""Small width inequalities in SplitDenominators.md. Only integers."""
from math import factorial

for k in range(11, 128):
    m = (k - 1) // 2
    T = max(134, max((k + 3 - 4*n)**n for n in range(1, (k + 1)//4 + 1)))
    L = T * (k - m)**m - m
    F, u = factorial(k - 1), k//2 + 1
    assert F < L * factorial(k - 1 - k//2), k
    assert F**(u + 2) < (L * factorial(u + 1))**u, k
    assert 25 * k**k < (16 * L)**2, k
print("Verified all three inequalities for 11 <= k <= 127.")
