# 336. Stability from the absolute sizes of both regulator pools

Fix positive kinetics, growth m≥0, E>0, and a positive equilibrium
on the prescribed totals. Write P=y+h for total phosphorylated OmpR,
Q=R−P=r+c for the unphosphorylated pool and K=N+O for the removal
complex exit rate. All comparisons below are sufficient for global
asymptotic stability with uniform attraction on compact sets. All
nonnegative starts are allowed at positive growth. At zero growth
use the fixed totals and the usual stationary boundary exception.

**Theorem.** It suffices that

    P ≥ 13E,    Q ≥ 13E,    CF ≤ B(D+F),    J ≤ 2N+O.

The last two comparisons say that productive ATP capture is no faster
than ADP capture and that transfer catalysis is at most chemical exit
from the removal complex plus its noncatalytic dissociation rate.
Neither association constant for the regulator enters these inequalities.
The pool tests count complexes, so free OmpR need not be distinguished
from bound OmpR within either phosphorylation state. The test does
not assume a given stimulus or a fixed phosphorylation percentage.
At R=26E it permits only 50% phosphorylation. At R=100E the range is
13–87%. These are model conditions, without joint experimental calibration.

**General test.** For G≥0 let α=CF/[B(D+F)] and ν=1/T with
T=(C+D+F)/(CF)+1/J. Either of the following suffices when
min(P,Q)≥(9+4G)E. One may instead use min(y,r)≥4(2+G)E.

1. α≤G and ν≤N+GK.
2. [ν+kY(O+ν)/K]/A + max(0,(O+ν)/K−1) ≤ G, where Y≥y,
   for example Y=P.

Use G=1 and ν≤J for the opening theorem. With free pool measurements
one can also take α≤G and m(y+E)≤[N+(G−α)K]E. The numerical
comparison with [195](195_tent_decay.md) concerns stability alone.
The earlier theorem also bounds the relaxation time explicitly. No
such time guarantee is asserted here.

## Proof

Use the potential of [181](181_turnover.md) with rate λ, ADP coefficient
b and e=max(0,(λ−N)/K). It exists for α≤G by αE≤y. Otherwise the
second test gives kyO/K≤Aα. Since νb≤α(ν−λ) and 0≤λ≤ν,
the first test gives νe≤Gλ and b+e≤G. For the second use
Ab=λ+ky(O+λ)/K. For the growth alternative use b≤α and
λE≤m(y+E) by the stationary potential identity.

Set W=(1+G)E, H=W+E and M=4H. Suppose y,r≥M. Use the standard
potential width W and the separate factors

    ρ=(y+E)/R,    j=(y+E)/(y+E+r).

Both are at most one. The core bounds for free y,r have respective
widths W+ρE,H. The transfer term v=λp/r has vr≤m(y+E) since
p≤E. Hence v/(m+u+v)≤j for the positive removal coefficient u.
This distinction between ρ and j allows the same proof at high and
low fractions.

In the endpoint gain of [203](203_share.md) take a=1/y, b₀=1/M,
n=1.415/M. Then a²+b₀²≤n². Since y≥M≥8E,

    y/j = y+ry/(y+E) ≥ 17M/9,     Maj ≤ 0.53.

The gain multiplied by M is at most

    Ma W/2 + 0.53(E/2+H) + (W+E)/2 + H + E/2 + 1.415(W+ρE).

If y≤2r, then ρ≤0.72 by R≥y+r and r≥8E. Use Ma≤1.
Otherwise Ma≤1/2 and ρ≤1. In either case multiplying the bound
by 1.012 gives strictly less than 4H=M, using W≥E. Apply the
finite-time endpoint theorem. Finally h,c≤E account for the loss
of one sensor equivalent when using total pools.

## Exact realization throughout the fraction range

Take m=E=1 and any P,Q≥13. Set the six sensor concentrations equal
to 1/6, y=P−1/6 and r=Q−1/6. In reaction order set

    (12P+4,12P+6,12P+4,1,12P+2,(12P+2)/r,1,12P,(12P+1)/y,6P,6P).

All balances hold, α≤1 and J=K. Thus for every 0<f<1 and every
R≥max(13/f,13/(1−f)), the choice P=fR, Q=(1−f)R gives a stable
example. Rates vary across the family.

## Lean

- [twin_gain](lean/ResidenceTwinGain.lean) and [twin_global](lean/ResidenceTwin.lean)
- [twin_width, twin_bound and twin_rates](lean/ResidenceTwinRates.lean)
- [twin_pools, twin_thirteen and twin_load](lean/ResidenceTwinPools.lean)
- [twin_family and twin_fraction](lean/ResidenceTwinFamily.lean)
