# Positivity of the third Hurwitz minor

Use the kinetic coefficients of the local stability section. In this
calculation the state is arbitrary and strictly positive. Dilution is
nonnegative. First take zero dilution with that same state.

## Grouped quartic

Write v=B+C+D+F, b=v+A, u=B(D+F)+CF, e=u+A(C+D+F), f=ACF,
t=N+O+M and o=MO. Form the monic quartic with coefficients

    p=b+t+L, q=e+tb+Lv+o, r=f+te+Lu+ob, s=tf+oe.

The bounds be≥3f, b²≥2e+B², t²≥4o, bv≥e+u, u≤e and ev≥f
give pq≥3r, pr≥4s, p²−2q≥B²+L² and pq−r≥BLO.
They also give r(pq−r)>p²s. To see this, expand the difference
in L. With d=be−f the constant term is

    (f+te+t³)d + b(t²d−fo) + o[bt(b²−2e)+b²t²+bot+ft].

Since d≥2f this is positive. The cubic term has coefficient vu.
The linear and quadratic coefficients are grouped into nonnegative
sums in [quartic_third](../../../LeanTheory/Design/EnvZGrowthQuartic.lean).

## Coupling the transfer branch

Let z=G+H+I'+J and y=J(H+G), so z²≥4y. Multiply the quartic
by the quadratic with coefficients z,y. This reproduces a₁=z+p,
a₂=y+zp+q and a₃=yp+zq+r exactly. With d₀=yq+zr+s, e₀=yr+zs,
the next two coefficients satisfy

    a₄=d₀−JGCF−HJMO,
    a₅=e₀−JGCF(A+t+L)−HJMOb+MOACF−HJBLO.

Consequently a₁a₄−a₅≤a₁d₀−e₀+yBLO. The third minor of the
product, with h=pq−r, is

    rh−p²s + z[py(p²−2q)+2ry+py²+qh−ps]
           + z²[ph+p²y] + z³h.

Here qh≥ps follows from rh>p²s and r≤pq.
The terms zpy(p²−2q) and z²ph cover the correction (z+p)yBLO
by p≥O, p²−2q≥2BL, h≥BLO and z²≥4y. All other terms are
nonnegative with strictness from the quartic.

## Growth

Writing a,b,c,d,e for the first five descending coefficients of the
sextic after its leading one, the same comparisons yield ab≥3c,
ac≥4d, b²≥2d. Also ab²+4e≥0 since a≥L, b≥HJ+BO and e≥−HJBLO.
These imply that every positive degree coefficient in the translation
of Δ₃ by m is nonnegative. The constant term is strictly positive.
See [translation_third and third_positive](../../../LeanTheory/Design/EnvZGrowthThird.lean).
