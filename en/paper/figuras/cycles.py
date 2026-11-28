"""Exact extension counts for two degree-two boards of order seven."""
from itertools import combinations
from drawing import *


def example():
    rows = ((2, 3, 4, 5, 6, 7, 1), (2, 1, 4, 5, 6, 7, 3))
    boards = [support((tuple(range(1, 8)), p)) for p in rows]
    counts = []
    for g in boards:
        assert all(sum(line) == 2 for line in (*g, *zip(*g)))
        squares = [(i, j, s, t) for i, j in combinations(range(7), 2)
                   for s, t in combinations(range(7), 2) if g[i][s]*g[i][t]*g[j][s]*g[j][t]]
        allowed = extensions(g)
        counts.append((squares, len(allowed)))
    assert counts == [([], 579), ([(0, 1, 0, 1)], 580)]
    assert Fraction(counts[1][1], counts[0][1]) == Fraction(580, 579)
    return boards


def draw():
    first, second = example()
    c = page(__file__, 167, "Four occupied cells and the number of rows avoiding them")
    for x, p, title, note in [(14, first, "A   One 7-cycle in σ", "c₄(G) = 0     F₁(G) = 579"),
                              (241, second, "B   A 2-cycle and a 5-cycle", "c₄(G) = 1     F₁(G) = 580")]:
        text(c, x, 151, title, 9.6, bold=True)
        text(c, x+26, 135, "Symbol", 7.6, MUTED)
        marked = tuple((i, j) for i in (0, 1) for j in (0, 1)) if p is second else ()
        board(c, x+26, 119, 13.1, p, matrix=True, marked=marked)
        if marked:
            left, top, side = x+26, 119, 26.2
            pts = [(left, top), (left+side, top), (left+side, top-side), (left, top-side), (left, top)]
            path(c, pts, OCHRE, 1.4)
        text(c, x+127, 85, "Latin", 7.5, MUTED)
        text(c, x+127, 75, "columns", 7.5, MUTED)
        text(c, x, 9, note, 9.6, bold=True)
    path(c, [(218, 10), (218, 158)], RULE, .6)
    c.save()


if __name__ == "__main__":
    draw()
