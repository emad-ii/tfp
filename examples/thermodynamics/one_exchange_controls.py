#!/usr/bin/env python3
"""Exact independent controls for the illustrated two-level partial swap."""
from fractions import Fraction
from itertools import product


def cost(q, g):
    """exp(N*KL(q/N || g/M)), exactly for a supported comparison."""
    n, m = sum(q), sum(g)
    out = Fraction(m, n) ** n
    for x, y in zip(q, g):
        if x:
            out *= Fraction(x, y) ** x
    return out


def mix(q, g, a, b):
    return tuple(a * x + b * y for x, y in zip(q, g))


def check():
    labels = list(product(range(2), repeat=2))
    exchange_checks = contraction_checks = scale_checks = warm_checks = 0
    for counts in product(range(3), repeat=4):
        if not sum(counts):
            continue
        joint = dict(zip(labels, counts))
        n = sum(counts)
        old_a = sum(joint[i, j] for i, j in labels if i)
        old_b = sum(joint[i, j] for i, j in labels if j)
        for a, b in product(range(4), repeat=2):
            if not a + b:
                continue
            out = {(i, j): a * joint[i, j] + b * joint[j, i] for i, j in labels}
            qa = sum(out[i, j] for i, j in labels if i)
            qb = sum(out[i, j] for i, j in labels if j)
            assert sum(out.values()) == (a + b) * n
            assert qa == a * old_a + b * old_b and qb == a * old_b + b * old_a
            assert qa + qb == (a + b) * (old_a + old_b)
            if b:
                assert (qa == (a + b) * old_a) == (old_a == old_b)
                assert (qa > (a + b) * old_a) == (old_b > old_a)
            exchange_checks += 1
    for n in range(2, 9):
        for x, y, a, b in product(range(n + 1), range(1, n), range(4), range(4)):
            if not a + b:
                continue
            q, g = (n - x, x), (n - y, y)
            qe, ge = mix(q, g, a, b), mix(g, g, a, b)
            left, right = cost(qe, ge), cost(q, g) ** a
            assert left <= right
            if a and b and q != g:
                assert left < right
            if b and q != g:
                assert left < cost(q, g) ** (a + b)
            if not a:
                assert qe == ge and left == right == 1
            if not b:
                assert left == right
            assert cost(qe, tuple(3 * v for v in ge)) == left
            contraction_checks += 1
            scale_checks += 1
    for baths in product(((0, 1, 1), (1, 2, 3), (5, 1, 2)), repeat=4):
        q = 1
        for a, b, g in baths:
            q = a * q + b * g
            assert q > 0
        warm_checks += 1

    # Deliberately break the hypotheses or the bound.
    q, g = (4, 0), (2, 2)
    assert cost(mix(q, g, 1, 1), g) > 1  # partial swap need not fully equilibrate
    assert cost(mix(g, (3, 1), 0, 1), g) > 1  # reference bath mismatch
    assert (1, 0) != (0, 1) and mix((1, 0), (0, 1), 1, 0) == (1, 0)  # inactive contact
    assert mix((0, 1), (1, 0), 0, 1)[1] == 0  # a zero-temperature, full-reset bath
    print(f"PASS: {exchange_checks} exchange, {contraction_checks} KL, "
          f"{scale_checks} reference-scaling, {warm_checks} schedule, 4 negative controls")


if __name__ == "__main__":
    check()
