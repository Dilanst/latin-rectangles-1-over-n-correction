"""Draw the 23 exact ordinates. Pass --rebuild-transfer to repeat the larger transfer."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
from sys import argv

import one_row_counts
import transfer
from drawing import *


def read_counts():
    data = Path(__file__).with_name("counts.txt").read_bytes()
    expected = "f95e7f131272689f786919cffebc5b33b87cfa07de5dea00baac59415a5ff4aa"
    assert sha256(data).hexdigest() == expected
    result = defaultdict(dict)
    for block in data.decode("ascii").strip().split("\n\n"):
        lines = block.splitlines()
        a, b, n = map(int, lines[0].split())
        mid = lines.index("/")
        result[a, b][n] = Fraction(int("".join(lines[1:mid])), int("".join(lines[mid+1:])))
    result[2, 1] = one_row_counts.scaled([100, 400, 800, 1600, 3200])
    return result


def check(data, rebuild=False):
    # Enumerate both Latin rows for order four, then count one or two extensions.
    perms = list(permutations(range(1, 5)))
    supports = Counter(support((p, q)) for p in perms for q in perms if all(x != y for x, y in zip(p, q)))
    for b in (1, 2):
        def count(g):
            p = extensions(g)
            return len(p) if b == 1 else sum(all(x != y for x, y in zip(u, v)) for u in p for v in p)
        total = sum(count(g)*size for g, size in supports.items())
        ratio = Fraction(total*len(supports), sum(supports.values())*sum(map(count, supports)))
        target = (one_row_counts.scaled([4])[4] if b == 1 else
                  transfer.scaled(4, transfer.weighted([4], 2)[4], transfer.weighted([4], 1)[4]))
        assert (ratio-1)*4**4 == target
    rounded = {(2, 1): [26288, 25315, 25157, 25078, 25039],
               (2, 2): [56738, 56083, 55544, 55093, 54710],
               (3, 1): [66107, 59030, 58198, 57301, 56581, 55990, 55733],
               (4, 1): [102171, 100483, 98994, 97670, 95419, 93577]}
    for pair, values in rounded.items():
        assert [round(v*10**5) for n, v in sorted(data[pair].items())] == values
    if rebuild:
        orders = sorted(data[2, 2])
        full, half = transfer.weighted(orders, 2), transfer.weighted(orders, 1)
        assert all(transfer.scaled(n, full[n], half[n]) == data[2, 2][n] for n in orders)


def expansion(x):
    return Fraction(1, 4) + 5*x/4 + 179*x*x/48 + 51*x**3/8


def draw():
    data = read_counts()
    check(data, "--rebuild-transfer" in argv)
    c = page(__file__, 229, "A fixed-degree decoupling ratio against reciprocal order")
    panels = [
        ((2, 1), 0, 111, .0105, (.249, .265), [.25, .255, .26], [.005, .01]),
        ((2, 2), 224, 111, .027, (.495, .575), [.50, .53, .56], [.01, .02]),
        ((3, 1), 0, 13, .053, (.49, .68), [.50, .57, .64], [.02, .04]),
        ((4, 1), 224, 13, .055, (.73, 1.05), [.75, .85, .95], [.02, .04])]
    for (a, b), left, bottom, xmax, yrange, yy, xx in panels:
        x0, x1 = left+33, left+208
        text(c, left+6, bottom+87, f"(a, b) = ({a}, {b})", 9.3, bold=True)
        limit = Fraction(b*(a-1), 4)
        label = ("Conjectured " if b == 2 else "Limit ") + str(limit)
        text(c, x1, bottom+87, label, 7.8, OCHRE, align="right")
        xticks = [(0, "0")] + [(x, str(x)) for x in xx]
        xy = axes(c, x0, x1, bottom+16, bottom+76, (0, xmax), yrange, xticks,
                  [(y, f"{y:.3f}".rstrip("0").rstrip(".")) for y in yy])
        path(c, [xy(0, float(limit)), xy(xmax, float(limit))], OCHRE, 1.1, (3, 2))
        if (a, b) == (2, 1):
            samples = [Fraction(i*105, 10000*160) for i in range(161)]
            path(c, [xy(float(x), float(expansion(x))) for x in samples], INK, 1.2)
        for n, value in data[a, b].items():
            dot(c, *xy(1/n, float(value)), 2.15, PAPER, TEAL)
    text(c, 5, 216, "Scaled ratio  n⁴(Q − 1)", 10, bold=True)
    path(c, [(232, 219), (244, 219)], INK, 1.2)
    text(c, 248, 216, "Four-term expansion, (2, 1)", 8)
    text(c, 223, 4, "Reciprocal order, 1/n", 8.3, align="center")
    c.save()


if __name__ == "__main__":
    draw()
