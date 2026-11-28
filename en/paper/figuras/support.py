"""A square split into two pairs of rows and the sum over all supports."""
from collections import Counter
from itertools import permutations
from drawing import *


def example():
    rows = tuple(tuple(int(x) for x in row) for row in ("1234", "2143", "3412", "4321"))
    perms = list(permutations(range(1, 5)))
    counts = Counter(support((p, q)) for p in perms for q in perms if all(i != j for i, j in zip(p, q)))
    complement = lambda g: tuple(tuple(1-v for v in row) for row in g)
    g = support(rows[:2])
    assert complement(g) == support(rows[2:])
    assert counts[g] == counts[complement(g)] == 4
    fibers = Counter((a, counts[complement(h)]) for h, a in counts.items())
    assert fibers == {(4, 4): 18, (2, 2): 72}
    direct = sum(all(len(set(col)) == 4 for col in zip(*board)) for board in permutations(perms, 4))
    assert direct == sum(a*counts[complement(h)] for h, a in counts.items()) == 576
    assert Fraction(direct, len(counts)) / Fraction(sum(counts.values()), len(counts))**2 == Fraction(10, 9)
    return rows, g, complement(g)


def draw():
    rows, g, other = example()
    c = page(__file__, 165, "A Latin square split between two complementary supports")
    for x, title in ((7, "A   Latin square"), (152, "B   Support G"), (299, "C   Complement")):
        text(c, x, 149, title, 10.2, bold=True)
    board(c, 24, 119, 18, rows, row_tints={0: SEA, 1: SEA, 2: SAND, 3: SAND})
    path(c, [(23, 83), (97, 83)], INK, 1.5)
    board(c, 171, 119, 18, g, matrix=True)
    board(c, 316, 119, 18, other, matrix=True)
    text(c, 24, 133, "Column", 7.7, MUTED)
    for x in (171, 316):
        text(c, x, 133, "Symbol", 7.7, MUTED)
        text(c, x, 33, "Rows index Latin columns", 7.2, MUTED)
    text(c, 24, 33, "First two | last two", 7.2, MUTED)
    path(c, [(9, 25), (438, 25)], RULE, .55)
    text(c, 18, 8, "For this support", 8, MUTED)
    text(c, 149, 8, "A(G) = 4", 9.2, TEAL, True)
    text(c, 254, 8, "F₂(G) = 4", 9.2, TEAL, True)
    text(c, 432, 8, "4 × 4 = 16", 9.2, bold=True, align="right")
    c.save()


if __name__ == "__main__":
    draw()
