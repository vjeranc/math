"""One pass for generic translation degrees. Independent, distinct labels
are required. The expansion at the end is used only for the self-test."""
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Degree:
    p: int
    q: int
    # None means a nonconstant rational function of the independent offsets.
    lead: Fraction | None

    def target(self, t):
        """Translation degree of P - t Q."""
        if t == 0:
            return self.p
        return max(self.p, self.q) - int(self.p == self.q and self.lead == t)

    def combine(self, op, other):
        p, q, a = self.p, self.q, self.lead
        r, s, b = other.p, other.q, other.lead
        both = a is not None and b is not None
        if op == '*':
            return Degree(p+r, q+s, a*b if both else None)
        if op == '/':
            return Degree(p+s, q+r, a/b if both else None)
        if op not in ('+', '-'):
            raise ValueError(op)
        if op == '-' and b is not None:
            b = -b
        if p+s > r+q:
            return Degree(p+s, q+s, a)
        if p+s < r+q:
            return Degree(r+q, q+s, b)
        if not both:
            return Degree(p+s, q+s, None)
        if a+b == 0:
            return Degree(p+s-1, q+s, None)
        return Degree(p+s, q+s, a+b)


def degree(tree):
    """Tree = offset, or (operation, left, right)."""
    seen = set()

    def visit(node):
        if isinstance(node, int):
            if node in seen:
                raise ValueError("Each label must occur only once")
            seen.add(node)
            return Degree(1, 0, Fraction(1))
        op, left, right = node
        return visit(left).combine(op, visit(right))

    return visit(tree)


def self_test():
    from random import Random
    from translation import add, coordinates, top, derivative

    def mul(left, right):
        result = {}
        for m, a in left.items():
            for n, b in right.items():
                assert not m & n
                add(result, m | n, a*b)
        return result

    def combine(left, right, factor):
        out = left.copy()
        for m, b in right.items():
            add(out, m, factor*b)
        return out

    def raw(tree):
        if isinstance(tree, int):
            return {1 << tree: 1}, {0: 1}
        op, left, right = tree
        a, b = raw(left)
        c, d = raw(right)
        if op == '*':
            return mul(a, c), mul(b, d)
        if op == '/':
            return mul(a, d), mul(b, c)
        return combine(mul(a, d), mul(b, c), 1 if op == '+' else -1), mul(b, d)

    def leading(poly):
        h, form = top(coordinates(poly))
        direct, fact = poly, 1
        for i in range(1, h+1):
            direct, fact = derivative(direct), fact*i
        assert direct == {s: fact*c for s, c in form.items()}
        assert not derivative(direct)
        return h, form

    rng = Random(87)
    count = 0
    for n in range(1, 10):
        for _ in range(80):
            nodes = list(range(n))
            while len(nodes) > 1:
                a = nodes.pop(rng.randrange(len(nodes)))
                b = nodes.pop(rng.randrange(len(nodes)))
                nodes.append((rng.choice('+-*/'), a, b))
            tree = nodes[0]
            result = degree(tree)
            p, q = raw(tree)
            a, u = leading(p)
            b, v = leading(q)
            mask = next(iter(v))
            ratio = Fraction(u.get(mask, 0), v[mask])
            expected = ratio if u == {s: ratio*c for s, c in v.items()} else None
            assert result == Degree(a, b, expected)
            for t in (0, 1, n*n//4+1):
                assert leading(combine(p, q, -t))[0] == result.target(t)
            count += 1
    print(f"{count} trees checked against full symbolic expansion and differentiation")


if __name__ == '__main__':
    self_test()
    print(degree(('-', ('*', 0, 3), ('*', 1, 2))))
