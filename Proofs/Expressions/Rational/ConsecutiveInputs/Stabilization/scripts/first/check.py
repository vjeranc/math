"""Reproduce the six first occurrences with C++17 and the Python standard library."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

# (width, eventual gap, first starting input)
CASES = [(4, 5, 15), (5, 7, 30), (6, 13, 83), (7, 29, 249),
         (8, 67, 1042), (9, 134, 3002)]

# Postfix witnesses for starts left over after the one-variable search.
# A digit i stands for x+i. Each expression uses each digit at most once.
EXTRA = {
    8: {
        748: "73451-/-260-/+-",
        759: "745+30-/162-/+-",
        760: "74051-/+263-/--",
        841: "42531-/-60-/+7-",
        842: "25+460-/+31-/7-",
        843: "35142-/-60-/+7-",
        844: "3451-/+260-/-7-",
        853: "2340-/+6-571-/-",
        854: "3251-/+460-/-7-",
        855: "31542-/-60-/+7-",
        856: "14+260-/+53-/7-",
        882: "1352-/+640-/-7-",
        887: "6540-/-31-/72-/",
        888: "5631-/+40-/72-/",
        889: "153-/6+40-/72-/",
        902: "3152-/+60-/74-/",
        903: "1352-/+60-/74-/",
        917: "21-5364-/-70-/+",
        952: "2431-/-70-/65--",
    },
    9: {
        2889: "5360-/-41-/82-/",
        2905: "472-563-/081-/-*-",
    },
}


def combine(a, b):
    """Positive exact results, also possible inputs to combine with b to get a."""
    yield a + b
    yield a * b
    if a != b:
        yield abs(a - b)
    if a % b == 0:
        yield a // b
    if b % a == 0:
        yield b // a


def split(indices):
    """Take a nonempty even subset for a constant, leaving at least one label."""
    for size in range(2, len(indices), 2):
        for left in combinations(indices, size):
            yield left, tuple(i for i in indices if i not in left)


@lru_cache(None)
def constants(indices):
    if len(indices) == 2:
        i, j = indices
        return {j - i}
    return {c for left, right in split(indices) if indices[0] in left
            for a in constants(left) for b in constants(right)
            for c in combine(a, b)}


def verify_extra(x, expr, width, target):
    used, stack = set(), []
    for c in expr:
        if c in '012345678'[:width] and c not in used:
            used.add(c)
            stack.append(x + int(c))
            continue
        if c not in '+-*/' or len(stack) < 2:
            raise ValueError(f'Bad expression at {width=}, {x=}')
        b, a = stack.pop(), stack.pop()
        if c == '/' and (not b or a % b):
            raise ValueError('Division must be exact')
        stack.append(a + b if c == '+' else a - b if c == '-' else
                     a * b if c == '*' else a // b)
    if stack != [target]:
        raise ValueError(f'Wrong value at {width=}, {x=}')


def verify_witnesses(width, target, first):
    labels = tuple(range(width))
    # Zero is (x_1-x_0)-(x_3-x_2).
    smaller = {c for size in range(2, width+1, 2)
               for group in combinations(labels, size) for c in constants(group)}
    if not set(range(1, target)) <= smaller:
        raise ValueError('Missing smaller target')

    # Every demand (indices, a) gives a way to finish at target if a is
    # supplied by any subset of indices. Process larger sets first.
    required = {labels: {target}}
    starts = set()
    for size in range(width, 0, -2):
        for indices in combinations(labels, size):
            for a in required.get(indices, ()):
                starts.update(a-i for i in indices if 0 <= a-i < first)
                for left, right in split(indices):
                    pending = required.setdefault(right, set())
                    for b in constants(left):
                        pending.update(combine(a, b))
    for x, expr in EXTRA.get(width, {}).items():
        verify_extra(x, expr, width, target)
        starts.add(x)
    if starts != set(range(first)):
        raise ValueError(f'Uncovered starting inputs at {width=}')


def main():
    source = Path(__file__).with_name('exclude.cpp')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'exclude'
        run(['c++', '-O3', '-std=c++17', source, '-o', exe], check=True)
        for width, target, first in CASES:
            if width >= 7:
                verify_witnesses(width, target, first)
            run([exe, str(width), str(target), str(first)], check=True)
            print(f'Width {width}: gap {target} first occurs at x = {first} '
                  f'(integer and rational intermediates)', flush=True)


if __name__ == '__main__':
    main()
