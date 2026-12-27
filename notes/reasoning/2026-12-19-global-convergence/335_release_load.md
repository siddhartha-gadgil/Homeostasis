# 335. Global stability from removal and release without delivery timing

Use positive rates, m≥0, E>0 and a positive equilibrium on the prescribed
totals with R≥35E and 8.4E≤P=y+h≤0.30R. Write K=N+O for chemical exit
from the removal complex, k for its association constant and A for ADP
release. Let a,h,p denote free ADP-bound sensor, the removal complex and
free phosphorylated donor, respectively.

**Theorem.** Global asymptotic stability and uniform attraction on compact
sets hold if

    K ≥ 21m,      A ≥ 23m + 3kP.

This needs no partition of the measured phosphorylated pool, no sensor
state concentrations and no phosphate delivery rates. Relative to [196](196_removal.md)
the comparison with growth no longer grows with R/E, an important
distinction when regulator is far more abundant than sensor. The term
kP still depends on the absolute regulator concentration. At R=35E the lower bound means 24% phosphorylation. At R=70E
it means 12%. Separate observations motivate the original 24–30% band and the kinetic hypotheses require
independent verification. For positive growth all nonnegative starts
are allowed. At zero growth the fixed totals and usual stationary
boundary exception apply.

**Flux alternatives.** Each row suffices independently.

| Further pool information | Exit | Release |
|---|---|---|
| none | K≥21m | Aa≥2Oh+23m(a+h) |
| 3p≤E | K≥15m | Aa≥Oh+11.5m(a+h) |
| R≥70E and P≥16.8E | K≥20m | Aa≥Oh+22m(a+h) |

The first row gives the kinetic theorem since (K+m)h=kay≤kaP and
2O+23m≤3(K+m). Unlike [332](332_release_flux.md) the comparisons
do not involve the time T. This matters if phosphate supply is fast
and 1/T exceeds K. Only the second row limits free donor occupancy.

## Proof

Use V=max(35E,10P/3) in the first two rows, V=max(70E,10P/3)
in the last. Then V≤R and 0.24V≤P≤0.30V. For the scaled endpoint
estimate use S=V/35. The actual total R only relaxes the pool inequality
y+S≤ρV, and r_free=R−P−c≥V−P−S. This is the extend_band
argument of [222](222_scaled.md).

Write D=m(P+E)/E. The potential of [205](205_cycle.md)
has rate λ, ADP coefficient b and exit correction e. For L≥0 with
LE≤S suppose m≤K and

    Oh+D(a+h) ≤ LAa.

For 0≤r≤D the balance (K+m)h=kay gives

    a[r+ky(O+r)/K] = ra+(1+m/K)(O+r)h ≤ (1+m/K)LAa.

The potential exists. Indeed if competition α≤2L, use αE≤2S≤y.
Otherwise use the last bound at r=0 to get kyO/K≤2LA≤αA.
By the stationary potential identity and the lower bound −E on its
sensor contribution, λ≤D. Substitution gives b≤L(1+m/K) and
e=max(0,(O+λ)/K−1)≤D/K. Thus

    z=(b+e)E/S ≤ LE/S + m(P+E+LE)/(KS).

For transfer use the actual free donor pool. If (P+E)p≤d r_free E,
where r_free=R−P−c, then v=λp/r_free≤md. Hence
v/(m+u+v)≤d/(1+d) for the positive removal coefficient u.
By the scaled endpoints and sucrose bounds of [222](222_scaled.md)
it suffices that z+4d/(1+d)≤2.4.

For the three rows take the following upper bounds.

| L | d | z |
|---|---|---|
| S/(2E) | 23/47 | 15/14 |
| S/E | 23/141 | 11/6 |
| S/(2E) | 22/48 | 1.075 |

Indeed P+E≤11.5S and r_free≥23.5S. In the last row one has P+E≤11S,
r_free≥24S. Multiply each release inequality by its corresponding
scale to get the required bound. Each row meets the final budget.

## Separation

Take n≥26, m=E=1, R=4n, P=n. In species order choose

    (0.001,0.01,0.01,0.959,3n−0.01,0.01,n−0.01,0.01).

Set A=700, N=1, O=20 and k=220/(n−0.01). The other rates are in
largeRates. All eight balances and the kinetic theorem hold while
h=10a, α>n, KT<1 and the removal test of 196 fails. Thus 16h≤a
fails and no M≤K has MT≥1. This synthetic family varies rates with n.
It establishes separation from these specific tests.

## Lean

- [load_cost and load_potential](lean/ResidenceLoad.lean)
- [load_share and load_global](lean/ResidenceLoadShare.lean)
- [load_band and load_rows](lean/ResidenceLoadBand.lean)
- [load_absolute, load_kinetic and load_abundance](lean/ResidenceLoadKinetic.lean)
- [large_family](lean/ResidenceLoadFamily.lean) and [large_outside](lean/ResidenceLoadOutside.lean)
