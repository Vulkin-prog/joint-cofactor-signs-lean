"""Exact polynomial check of the repeated-prime correction in docs/masks.md."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod


def multiply(a, b):
    return combine(
        (tuple(sorted(x + y)), u * v) for x, u in a.items() for y, v in b.items())


def combine(items):
    result = {}
    for k, v in items:
        result[k] = result.get(k, 0) + v
    return {k: v for k, v in result.items() if v}


def linear(parts):
    return combine((k, c * v) for c, a in parts for k, v in a.items())


def mask(row, c, slope):
    out = {(): Q(1)}
    for p in row:
        out = multiply(out, {(): c, (p, p): slope})
    return out


def odd(row, c):
    return linear((Q(e, 2), mask(row, c, Q(2 * e, 3))) for e in (1, -1))


def repeated(row, other):
    # p represents a square root of a mark, so (p,p) represents its mark.
    # Average the random signs explicitly. The two rotations by 1 and i
    # pick degree 2 in the first row. The real odd part picks the other row.
    points = sorted(set(row))
    samples = list(product((1, -1), repeat=len(points)))
    m = sum(prod(s[points.index(p)] for p in row) for s in samples)
    rot = [(1, 0), (0, 1), (-1, 0), (0, -1)][len(row) % 4]
    odd_factor = Q(1 - (-1)**len(other), 2)
    factor = Q(m, len(samples)) * odd_factor / 2
    if factor * rot[1]:
        raise ArithmeticError("Imaginary part survived")
    return multiply({row: factor * (1 - rot[0])}, mask(other, 0, 1))


def score(row):
    return combine(((p, p), 1) for p in set(row))


def main():
    n = 0
    for size in range(4):
        for row in combinations_with_replacement(range(6), size):
            l = tuple(x for x in row if x < 3)
            r = tuple(x for x in row if x >= 3)
            original = linear((c, multiply(odd(l, s), odd(r, s)))
                              for c, s in [(Q(9, 2), Q(1, 3)), (Q(-9, 4), Q(-1, 3))])
            corrected = linear([(1, original), (-1, repeated(l, r)), (-1, repeated(r, l))])
            target = multiply(score(l), score(r))
            if corrected != target:
                raise ValueError((l, r, corrected, target))
            n += 1
    print(f"{n} exact multiset identities on two disjoint three-prime alphabets")


if __name__ == "__main__":
    main()
