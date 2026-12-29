"""Expose paired differences and apply the finite test in Support.md.
Inputs are binary trees with distinct integer labels, as in degree.py.
A Pair is a contracted subtraction, not a new scalar allowed in the grammar.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from degree import Degree, degree


@dataclass(frozen=True)
class Pair:
    positive: int
    negative: int


@dataclass(frozen=True)
class Summary:
    deg: Degree
    u: int
    r: int
    np: int   # largest moving count in a numerator monomial
    nq: int   # largest moving count in a denominator monomial

    @property
    def reserve(self):
        return self.u - 4*max(self.np-self.deg.p, self.nq-self.deg.q)


@cache
def summary(node):
    if isinstance(node, Pair):
        return Summary(Degree(0, 0, None), 0, 1, 0, 0)
    if isinstance(node, int):
        return Summary(Degree(1, 0, Fraction(1)), 1, 0, 1, 0)
    op, left, right = node
    a, b = summary(left), summary(right)
    p, q = a.np, a.nq
    r, s = b.np, b.nq
    if op == '*':
        np, nq = p+r, q+s
    elif op == '/':
        np, nq = p+s, q+r
    else:
        np, nq = max(p+s, q+r), q+s
    return Summary(a.deg.combine(op, b.deg), a.u+b.u, a.r+b.r, np, nq)


def signed_terms(node, sign=1):
    if isinstance(node, (Pair, int)) or node[0] not in ('+', '-'):
        yield sign, node
        return
    op, left, right = node
    yield from signed_terms(left, sign)
    yield from signed_terms(right, -sign if op == '-' else sign)


def regroup(node):
    if isinstance(node, (Pair, int)):
        return node
    op, a, b = node
    left, right = regroup(a), regroup(b)
    result = op, left, right
    if op not in ('+', '-'):
        assert summary(result).reserve >= 0
        return result
    # Pair even when optional. On every rewrite the number of atoms decreases.
    terms = list(signed_terms(result))
    pos = next((i for s, i in terms if isinstance(i, int) and s > 0), None)
    neg = next((i for s, i in terms if isinstance(i, int) and s < 0), None)
    if pos is None or neg is None:
        assert summary(result).reserve >= 0
        return result
    reduced = Pair(pos, neg)
    for sign, part in terms:
        if part != pos and part != neg:
            reduced = ('+' if sign > 0 else '-'), reduced, part
    return regroup(reduced)


def analyze(tree, target):
    """Report the matching and the bound on target monomials, before specialization."""
    if target <= 2:
        raise ValueError("The support theorem requires target > 2")
    summary.cache_clear()
    expected = degree(tree)
    reduced = regroup(tree)
    info = summary(reduced)
    assert info.deg == expected
    assert max(info.np, info.nq) <= info.deg.target(target) + info.u//4
    return reduced, info


def minimum_loss(k, r, u):
    """Smallest degree loss passing the finite necessary test. None excludes a late root."""
    if k < 4 or u < 1 or r < 0 or 2*r+u > k:
        raise ValueError("Invalid width or pair counts")
    m = (k-1)//2
    z = (k-m)**m
    right = (1 << u)*(k-r)**r * Fraction(k, 2)**(u//4 + 1)
    for loss in range(u):  # positive specialized degree, generic degree at most u
        if z < right:
            return loss
        right *= Fraction(k, 2)
    return None


def self_test():
    from random import Random

    def raw(node, inputs):
        if isinstance(node, int):
            return inputs[node], 1
        if isinstance(node, Pair):
            return inputs[node.positive]-inputs[node.negative], 1
        op, left, right = node
        a, b = raw(left, inputs)
        c, d = raw(right, inputs)
        return {'+': (a*d+b*c, b*d), '-': (a*d-b*c, b*d),
                '*': (a*c, b*d), '/': (a*d, b*c)}[op]

    rng = Random(107)
    count = 0
    for n in range(1, 17):
        for _ in range(80):
            nodes = list(range(n))
            while len(nodes) > 1:
                a = nodes.pop(rng.randrange(len(nodes)))
                b = nodes.pop(rng.randrange(len(nodes)))
                nodes.append((rng.choice('++---*/'), a, b))
            original = nodes[0]
            reduced, info = analyze(original, max(n, 3))
            assert info.u+2*info.r == n
            for values in (list(range(n)), rng.sample(range(-n, 2*n), n)):
                assert raw(original, values) == raw(reduced, values)
            count += 1
            summary.cache_clear()
    print(f"{count} regroupings checked, including the raw pairs at two specializations")
    example = ('-', ('+', 0, 3), ('+', 1, 2))
    assert analyze(example, 5)[1].r == 2
    example = ('-', ('*', 0, 3), ('*', 1, 2))
    assert analyze(example, 5)[1].reserve == 0
    assert minimum_loss(100, 20, 60) == 1
    assert minimum_loss(200, 40, 120) == 7
    print("At width 200 with 40 pairs and 120 moving literals, at least 7 degrees must disappear")


def exhaustive(max_size=6):
    """Renaming labels preserves the independent-variable bounds."""
    def trees(start, n):
        if n == 1:
            yield start
            return
        for split in range(1, n):
            for left in trees(start, split):
                for right in trees(start+split, n-split):
                    for op in '+-*/':
                        yield op, left, right

    count = 0
    for n in range(1, max_size+1):
        for tree in trees(0, n):
            reduced, info = analyze(tree, 3)
            assert info.u+2*info.r == n
            assert info.reserve >= 0
            # Only a target equal to the leading ratio can lower the degree.
            a = info.deg.lead
            if a is not None and abs(a) > 2:
                assert max(info.np, info.nq) <= info.deg.target(a) + info.u//4
            count += 1
    print(f"{count} ordered trees through {max_size} leaves checked up to relabeling")


if __name__ == '__main__':
    self_test()
    exhaustive()
