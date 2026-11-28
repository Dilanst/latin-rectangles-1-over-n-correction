"""First and second row terms on an exact grid and the change of normalisation."""
from drawing import *


def terms(t):
    g = t/(1-t)
    return (g*g-g)/6, (g**3-3*g)/12


def cumulative(n, k):
    values = [Fraction(0)]
    for m in range(k):
        t = Fraction(m, n)
        p, q = terms(t)
        u = 1-t
        alpha = 1/(2*u)-1/(6*u*u)-Fraction(1, 4)
        alpha1 = 1/(4*u*u)-1/(12*u**3)-Fraction(1, 12)
        assert alpha+p == alpha1+q == Fraction(1, 12)
        values.append(values[-1]+p/n+q/n**2)
    return values


def legend(c, x, y, ink, value, dash=()):
    path(c, [(x, y+2.4), (x+13, y+2.4)], ink, 1.5, dash)
    text(c, x+17, y, value, 8.2)


def draw():
    n, k = 20, 12
    values = cumulative(n, k)
    assert values[-1] == Fraction(-3778110337316509494847, 280346265322438720204800)
    assert Fraction(k, 12*(n-1)) == Fraction(1, 19)
    c = page(__file__, 176, "The row coefficients and their sum in the two normalisations")
    text(c, 5, 161, "A   Row coefficients", 10.2, bold=True)
    text(c, 226, 161, "B   Cumulative correction", 10.2, bold=True)
    ticks = [(0, "0"), (.2, "0.2"), (.4, "0.4"), (.6, "0.6")]
    a = axes(c, 32, 205, 51, 143, (0, .6), (-.18, .15), ticks,
             [(-.15, "−0.15"), (-.05, "−0.05"), (0, "0"), (.10, "0.10")])
    b = axes(c, 259, 436, 51, 143, (0, .6), (-.025, .057), ticks,
             [(-.02, "−0.02"), (0, "0"), (.02, "0.02"), (.04, "0.04")])
    for panel in (a, b):
        path(c, [panel(0, 0), panel(.6, 0)], LINE, .65)
    samples = [Fraction(j, 400) for j in range(241)]
    for i, ink, dash in ((0, TEAL, ()), (1, OCHRE, (3.6, 2))):
        path(c, [a(float(t), float(terms(t)[i])) for t in samples], ink, 1.6, dash)
    stairs = [b(0, 0)]
    for j in range(k):
        x = (j+1)/n
        stairs.extend([b(x, float(values[j])), b(x, float(values[j+1]))])
    path(c, stairs, TEAL, 1.6)
    guide = [b(0, 0), b(k/n, float(Fraction(k, 12*(n-1))))]
    path(c, guide, OCHRE, 1.5, (3.6, 2))
    text(c, 114, 23, "Row density, τ = m/n", 8.3, align="center")
    text(c, 352, 23, "Rectangle density, k/n", 8.3, align="center")
    legend(c, 43, 6, TEAL, "ψ(τ)")
    legend(c, 110, 6, OCHRE, "ψ₁(τ)", (3.6, 2))
    legend(c, 249, 6, TEAL, "Li scale")
    legend(c, 333, 6, OCHRE, "R′ scale", (3.6, 2))
    c.save()


if __name__ == "__main__":
    draw()
