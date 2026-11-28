"""The integral of the two cycle factors, evaluated with integer factorials."""
from math import factorial
from drawing import *


def multiply(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def factor(length):
    first, second = [2], [-2, 1]
    for _ in range(1, length):
        term = multiply([-2, 1], second)
        for i, coef in enumerate(first):
            term[i] -= coef
        first, second = second, term
    return second


def example():
    rows = ((1, 2, 3, 4, 5, 6), (2, 1, 4, 5, 6, 3))
    mask = support(rows)
    seq = [(2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 2)]
    assert all(mask[i][j] for i, j in seq)
    for i, a in enumerate(seq):
        for j, b in enumerate(seq):
            if i != j:
                assert (a[0] == b[0] or a[1] == b[1]) == ((i-j) % 8 in (1, 7))
    poly = multiply(factor(2), factor(4))
    assert poly == [4, -40, 106, -112, 54, -12, 1]
    assert sum(c*factorial(j) for j, c in enumerate(poly)) == len(extensions(mask)) == 80
    assert Fraction(80, factorial(6)) == Fraction(1, 9)
    return rows, mask, seq


def draw():
    rows, mask, seq = example()
    c = page(__file__, 165, "Cycle factors of a two-row forbidden board")
    text(c, 9, 149, "A   Two Latin rows", 10, bold=True)
    text(c, 10, 131, "Column", 7.8, MUTED)
    board(c, 23, 115, 19, rows)
    text(c, 10, 59, "σ = (1 2)(3 4 5 6)", 10, TEAL, True)
    text(c, 10, 39, "Cycle lengths 2 and 4", 8.5)
    text(c, 10, 17, "Integral = 80 admissible rows", 9.5, bold=True)
    path(c, [(212, 8), (212, 155)], RULE, .6)
    text(c, 227, 149, "B   Forbidden cells", 10, bold=True)
    text(c, 245, 131, "Symbol", 7.8, MUTED)
    board(c, 245, 115, 15, mask, True, seq, edge_marks=seq)
    text(c, 350, 86, "8 cells", 9.4, OCHRE, True)
    text(c, 350, 70, "Rows and symbols", 7.6, MUTED)
    text(c, 350, 58, "alternate along", 7.6, MUTED)
    text(c, 350, 46, "the marked cycle.", 7.6, MUTED)
    text(c, 227, 9, "Board rows index Latin columns.", 7.7, MUTED)
    c.save()


if __name__ == "__main__":
    draw()
