"""Weighted exact transfer for two rows avoiding a two-regular support."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, perm, prod


# The four exponents count matches of each colour and their occupied lines.
# Base 128 makes addition of the packed keys exact for every order used here.
X, Y, U, V = (128**i for i in range(4))


def add(p, q, factor=1):
    s = dict(p)
    for k, v in q.items():
        s[k] = s.get(k, 0) + factor * v
    return {k: v for k, v in s.items() if v}


def product(p, q):
    s = defaultdict(int)
    for i, v in p.items():
        for j, w in q.items():
            s[i+j] += v*w
    return {k: v for k, v in s.items() if v}


def transfer():
    """Successive incident edges may not use the same colour."""
    edges = [{(state & 1)*X + (state >> 1)*Y: 1 + (state == 3)} for state in range(4)]
    matrix = [[{} for _ in edges] for _ in edges]
    for i, edge in enumerate(edges):
        for j in range(4):
            for k, other in enumerate(edges):
                if (i & k) or (k & j):
                    continue
                key = U*bool(i | k) + V*bool(k | j)
                term = product(product(edge, other), {key: 1})
                matrix[i][j] = add(matrix[i][j], term)
    return matrix


def coefficients():
    matrix = transfer()
    tr = {}
    for i in range(4):
        tr = add(tr, matrix[i][i])
    coeff = [{0: 1}]
    for j in range(1, 5):
        total = {}
        for subset in combinations(range(4), j):
            for order in permutations(subset):
                inversions = sum(a > b for a, b in combinations(order, 2))
                term = {0: (-1)**(inversions+j)}
                for i, k in zip(subset, order):
                    term = product(term, matrix[i][k])
                total = add(total, term)
        coeff.append(total)
    return coeff + [{}], [product(tr, q) for q in coeff]


def functional(series, n):
    """Inclusion-exclusion for two permutations with disjoint cells."""
    facts = [factorial(k) for k in range(n+1)]
    binom = [[comb(i, j) for j in range(i+1)] for i in range(n+1)]
    total = 0
    for key, count in series.items():
        a, b, r, k = (key // unit % 128 for unit in (X, Y, U, V))
        if a > b or r > k:
            continue
        cmax = min(n-r, n-k, n-a, n-b)
        value = sum((-1)**c * binom[n-r][c] * binom[n-k][c]
                    * facts[c] * facts[n-a-c] * facts[n-b-c] for c in range(cmax+1))
        total += (-1)**(a+b) * (1+(a != b)) * (1+(r != k)) * count * value
    return total


def weighted(orders, twice_weight):
    """Coefficient recurrence for (exp(-z tr T)/det(I-zT))**w."""
    assert min(orders) >= 2 and max(orders) < 120 and twice_weight in (1, 2)
    coeff, tr_coeff = coefficients()
    recent = [{0: 1}]
    results = {}
    for n in range(max(orders)):
        out = {}
        for j, prev in enumerate(reversed(recent)):
            factor = (2**j) * perm(n, j)
            p = add({}, coeff[j+1], -2*(n-j)-twice_weight*(j+1))
            p = add(p, tr_coeff[j], -twice_weight)
            for shift, value in p.items():
                weight = value * factor
                for key, v in prev.items():
                    pos = key+shift
                    out[pos] = out.get(pos, 0) + weight*v
        out = {k: v for k, v in out.items() if v}
        recent = recent[-4:] + [out]
        if n+1 in orders:
            results[n+1] = functional(out, n+1)
    return results


def derangements(n, w):
    first, second = Fraction(1), Fraction(0)
    for k in range(1, n):
        first, second = second, k * (second + w*first)
    return second


def scaled(n, full, half):
    ratio = full * derangements(n, Fraction(1, 2)) / (half * derangements(n, 1))
    return n**4 * (ratio-1)
