"""Exact degree-two support averages for one additional row."""
from fractions import Fraction
from math import perm


def times(p, q):
    result = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return result


def plus(*parts):
    out = [0]*max(map(len, parts))
    for part in parts:
        for i, value in enumerate(part):
            out[i] += value
    return out


def moments(orders, c):
    """The two cycle weights are 1/c for c=1,2. Coefficients are scaled by n!."""
    # After z=cx the integrated cycle series is M(x)H(cx/D).
    # M=exp(2x)/[(1+x)(1+cx)^(2/c)], H=sum (1/c)^(rising r) x^r.
    # x^2 H'=(1-x/c)H-1 leads to A f'=B f-C M for f=M H(cx/D).
    e = times([1, 1], [1, c])
    d = times(e, [1, c])
    u = [v*(1-i) for i, v in enumerate(d)]
    w = plus([2*v for v in e], [-2, -2], [-1, -c])
    a_poly = times([0, 0, c], d)
    b_poly = plus(times([0, 0, c], times(w, [1, c])), times(u, plus(d, [0, -1])))
    c_poly = times(u, d)
    factor, integrated, masses = {0: 1}, {0: 1}, {0: 1, 1: 0}
    result = {}

    def coeff(poly, idx, seq, offset=0, start=0):
        return sum(v*perm(idx, j)*seq[idx-j+offset] for j, v in enumerate(poly)
                   if v and start <= j <= idx)

    for n in range(1, max(orders)+1):
        factor[n] = coeff(w, n-1, factor)-coeff(e, n-1, factor, 1, 1)
        integrated[n] = (coeff(a_poly, n, integrated, 1)-coeff(b_poly, n, integrated, 0, 1)
                         + coeff(c_poly, n, factor))
        if n >= 2:
            masses[n] = c*(n-1)*(masses[n-1]+masses[n-2])
        if n in orders:
            result[n] = Fraction(integrated[n], masses[n])
        for seq in (factor, integrated, masses):
            seq.pop(n-9, None)
    return result


def scaled(orders):
    full, half = moments(orders, 1), moments(orders, 2)
    return {n: n**4*(full[n]/half[n]-1) for n in orders}
