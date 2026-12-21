"""Exact upper bounds for the four corners in 176_competition.md."""
from fractions import Fraction as Q

e = Q(1, 30)
d = Q(2, 15)
for x, t, root, c0, c1, c2 in [
    (Q(1, 5), 0, 516734, 98754, 98935, 98059),
    (Q(1, 5), 1, 614015, 99964, 99942, 98786),
    (Q(3, 10), 0, 365529, 84210, 89988, 96152),
    (Q(3, 10), 1, 403888, 80370, 85870, 91748),
]:
    rho = x + e
    j = rho * (1 - (1 - rho) * t)
    Y, P = 1 / (x - e*t), 1 / (1 - rho)
    norm = Q(root, 100000)
    assert norm**2 >= Y**2 + P**2

    def h(delta):
        alpha = Q(6, 5) - 9*delta
        b = (1 + alpha)*e + rho*delta
        return Q(1011, 1000) * (
            (1 + delta)*Y*(b/2 + j*(e/2 + b + e))
            + P*(3*(b+e)/2 + e/2)
            + (1 + delta)*norm*(b + rho*e)
        )

    coefficients = h(0), 2*h(d/2) - (h(0)+h(d))/2, h(d)
    for value, upper in zip(coefficients, (c0, c1, c2)):
        assert value <= Q(upper, 100000) < 1
    print(x, t, *coefficients)
