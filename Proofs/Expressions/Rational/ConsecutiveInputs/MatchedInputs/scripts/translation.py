"""Exact coordinates for translating a multiaffine polynomial.

A monomial is the bit mask of its variables. Coefficients are integers.
Only independent input positions go into this representation. Keep the
original division guards separately when testing numerical expressions.
"""
from functools import cache
from itertools import product
from math import prod
from random import Random


@cache
def split(mask):
    """Match each 1 with the closest available 0 on its left."""
    stack, pairs, free = [], [], []
    for j in range(mask.bit_length()):
        if not (mask >> j) & 1:
            stack.append(j)
        elif stack:
            pairs.append((stack.pop(), j))
        else:
            free.append(j)
    return tuple(pairs), tuple(free)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def basis(mask, leading=False):
    """Expand a product of differences, optionally keeping its free literals."""
    pairs, free = split(mask)
    start = 0 if leading else sum(1 << j for j in free)
    terms = {start: 1}
    for i, j in pairs:
        terms = {m | (1 << pos): sign * value
                 for m, value in terms.items() for pos, sign in ((j, 1), (i, -1))}
    return terms


def add(poly, mask, value):
    total = poly.get(mask, 0) + value
    if total:
        poly[mask] = total
    else:
        poly.pop(mask, None)


def coordinates(poly):
    """Unit triangular elimination in descending order of masks."""
    remainder = {m: v for m, v in poly.items() if v}
    out = {}
    while remainder:
        pivot = max(remainder)
        c = out[pivot] = remainder[pivot]
        for m, v in basis(pivot).items():
            add(remainder, m, -c * v)
    return out


def top(coords):
    """Return the generic shift degree and its multiaffine leading coefficient."""
    h = max((len(split(s)[1]) for s in coords), default=-1)
    lead = {}
    for s, c in coords.items():
        if len(split(s)[1]) == h:
            for m, v in basis(s, leading=True).items():
                add(lead, m, c * v)
    return h, lead


def translate(poly, offsets):
    """Coefficients of the shifted polynomial in ascending degree."""
    out = {}
    for mask, coeff in poly.items():
        row = [coeff]
        for j in indices(mask):
            a = offsets[j]
            row = [a*v+w for v, w in zip(row+[0], [0]+row)]
        for power, value in enumerate(row):
            add(out, power, value)
    return out


def translated_coordinates(coords, offsets):
    out = {}
    for s, c in coords.items():
        pairs, free = split(s)
        val = c * prod(offsets[j] - offsets[i] for i, j in pairs)
        add(out, sum(1 << j for j in free), val)
    return translate(out, offsets)


def recovery_pairs(lead):
    """Find r disjoint swaps detecting a nonzero leading form of degree r."""
    coords = coordinates(lead)
    assert coords and all(not split(s)[1] for s in coords)
    r = max(s.bit_count() for s in coords)
    for s in coords:
        if s.bit_count() == r and sum(lead.get(m, 0)*v for m, v in basis(s).items()):
            return split(s)[0]
    raise AssertionError("A nonzero vector cannot be orthogonal to its span")


def swaps(values, pairs):
    for choices in product((False, True), repeat=len(pairs)):
        row = list(values)
        for do_swap, (a, b) in zip(choices, pairs):
            if do_swap:
                row[a], row[b] = row[b], row[a]
        yield row


def derivative(poly):
    result = {}
    for mask, c in poly.items():
        for j in indices(mask):
            add(result, mask ^ (1 << j), c)
    return result


def self_test():
    seen = set()
    for s in range(1 << 12):
        pairs, free = split(s)
        row = basis(s)
        assert max(row) == s and row[s] == 1
        key = (len(free), max(basis(s, leading=True)))
        assert key not in seen
        seen.add(key)
    rng = Random(2026)
    count = 0
    for n in range(1, 10):
        for _ in range(40):
            poly = {}
            for _ in range(2*n):
                s = rng.randrange(1 << n)
                for m, v in basis(s).items():
                    add(poly, m, v * (1 if s % 3 else -2))
            if not poly:
                continue
            coords = coordinates(poly)
            h, lead = top(coords)
            # Direct derivatives give D^h F = h! times the leading coefficient.
            direct, fact = poly, 1
            for i in range(1, h+1):
                direct, fact = derivative(direct), fact*i
            assert direct == {s: fact*c for s, c in lead.items()}
            assert not derivative(direct)
            values = rng.sample(range(-n, 2*n+1), n)
            assert translate(poly, values) == translated_coordinates(coords, values)
            pairs = recovery_pairs(lead)
            assert any(translate(poly, row).get(h, 0) for row in swaps(values, pairs))
            count += 1
    print(f"{len(seen)} basis pivots and {count} nonzero test polynomials checked")


if __name__ == "__main__":
    self_test()
    # y0*y3 - y1*y2 is constant only after the equally spaced specialization.
    example = {0b1001: 1, 0b0110: -1}
    coords = coordinates(example)
    assert coords == {0b1001: 1, 0b0110: -1}
    assert top(coords)[0] == 1
    assert translate(example, [0, 1, 2, 3]) == {0: -2}
    assert translate(example, [1, 0, 2, 3]) == {1: 2, 0: 3}
    print("y0*y3 - y1*y2 gives -2, then 2X+3 after swapping offsets 0 and 1")
    # The five-input cutoff witness, after clearing the denominator.
    witness = {4: 1, 24: -7, 10: 7, 17: 7, 3: -7}
    assert top(coordinates(witness))[0] == 1
    assert translated_coordinates(coordinates(witness), range(5)) == {1: 1, 0: -61}
    print("y2 - 7(y3-y0)(y4-y1) gives X-61")
