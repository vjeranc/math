"""Finite degree restrictions in Entropy.md, section 9. No expression enumeration."""
from fractions import Fraction
from math import comb, factorial
from sys import argv


def degree_bounds(k: int):
    if k < 44:
        raise ValueError("This uniform version needs k >= 44")
    m = (k - 1) // 2
    d = k - m
    D = d**m
    T, b, n = max(((k + 3 - 4*i)**i, k + 3 - 4*i, i)
                  for i in range(1, (k + 1)//4 + 1))
    # Bound e by its ninth Taylor sum and a geometric tail.
    lo = sum(Fraction(1, factorial(i)) for i in range(10))
    hi = lo + Fraction(11, 10 * factorial(10))

    def exponent(prefactor):
        i = 0
        while prefactor * d <= T * lo:
            prefactor *= d / lo
            i += 1
        return i

    s = exponent(d**4)
    g = exponent(hi)
    # Square both sides of the root estimate and clear denominators.
    def admissible(h, factor):
        q = k - h
        return (81*k*factorial(q)**2 * comb(k+q, h-1) * factor**2 >
                16 * comb(2*q, q) * (T*D-m)**2)

    def surviving(factor):
        return [h for h in range(1, k+1) if admissible(h, factor)]

    hit, guard = surviving(T), surviving(1)

    def loss(degrees, extra):
        return min((m+extra+1+((h-1)//2 if h >= 4 else 0)-h
                    for h in degrees), default=None)

    return dict(width=k, base=b, digits=n, s=s, g=g,
                hit_max_degree=max(hit, default=0),
                numerator_minus_h=loss(hit, s),
                denominator_minus_h=loss(hit, 0),
                guard_max_degree=max(guard, default=0),
                guard_degree_loss=loss(guard, g))


if __name__ == "__main__":
    for width in map(int, argv[1:] or [44, 100, 200]):
        print(degree_bounds(width))
