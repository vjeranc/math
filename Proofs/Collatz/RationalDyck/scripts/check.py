"""Verify every word in order. All inequalities use integers."""

import math
import sys


def verify(n, word):
    a, b = word.count("U"), word.count("D")
    if not (a and b and len(word) == a + b and math.gcd(a, b) == 1):
        raise ValueError(f"{n}: invalid letters or counts")
    x, gap = n, 0
    for i, move in enumerate(word, start=1):
        if move == "U":
            x, gap = 3*x + 1, gap + b
        else:
            if x % 2:
                raise ValueError(f"{n}: inexact halving at step {i}")
            x, gap = x//2, gap - a
        if gap <= 0 and i < len(word):
            raise ValueError(f"{n}: diagonal violation at step {i}")
    if x != 1 or gap != 0 or len(word) > 17 * (n-1).bit_length():
        raise ValueError(f"{n}: wrong endpoint or length")


def sharp_at_two():
    # A nondegenerate Dyck path must start with U, sending 2 to 7.
    frontier = {7}
    for length in range(1, 17):
        if 1 in frontier:
            raise ValueError(f"Shorter path from 2 starting with U, length {length}")
        frontier = {3*x+1 for x in frontier} | {x//2 for x in frontier if x % 2 == 0}
    if 1 not in frontier:
        raise ValueError("Expected 1 at length 17")


def check(limit):
    if limit < 2:
        raise ValueError("Empty range")
    for n in range(2, limit+1):
        fields = sys.stdin.readline().split()
        if len(fields) != 2 or int(fields[0]) != n:
            raise ValueError(f"Missing witness for {n}")
        verify(n, fields[1])
    if sys.stdin.readline():
        raise ValueError("Unexpected trailing data")
    sharp_at_two()
    print(f"Verified the sharp factor 17 for starts 2 through {limit:,}.")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 2**20)
