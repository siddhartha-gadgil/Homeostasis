# 232. A free sensor test even at high conditional occupancy

Use the notation of [231](231_flux.md) with z free EnvZ, a free
ADP-bound EnvZ, h the removal complex and P=y+h. All concentrations
in hypotheses are for a positive equilibrium. Rates, totals and
growth m are positive. Put D₀=a+h+z, q=CF/(D+F), α=q/B.

**Theorem.** Let R≥35E and 0.24R≤P≤0.30R. Either line suffices
for global asymptotic stability and compact-uniform attraction from
all nonnegative starts.

    24hP ≤ z²,    and (α ≤ 2 or O ≤ m).
    32hP ≤ D₀²,   and (α ≤ 2 or 96Oh ≤ mD₀).

The second version needs no resolution of a from z. The alternative
on flux can be read from O/m by [226](226_growing.md) using two
steady states. Either version permits almost all ADP-loaded sensor
to hold phosphorylated regulator. Both require small h on another
scale. These are sufficient comparisons, without a joint experimental
calibration. The first two protein comparisons have the same motivation
and limitations as in 231.

## Return estimate

More generally set w=(q+O)/m. Without any abundance restrictions

    (4R+z) w h < y z

suffices. Use the five driven rows of [210](210_capture.md). For
absolute peaks of equilibrium displacements on a compact core
write X for a+h, H for h, V for y+h, U for p+c. The flat bounds
give V≤wH and U≤2wH. Retain ADP release in the peak comparison
of 210 to get (A+m)X−AH≤2BU. Multiply by z and substitute
Bz=(A+m)a+mh. Since 4wh≤z, the term 4mwhH is absorbed by mzH.
Thus

    z(X−H) ≤ 4awH.

At an oriented peak of the complex, use the instantaneous free
output bounded by R and steady a as in 210. Then

    (N+O+m)zH ≤ k(4R+z)awH.

Since kay=(N+O+m)h the strict test forces H=0. The five rows
give equilibrium. See [stock_release](../../../LeanTheory/Design/EnvZDrivenStock.lean)
and [free_global](../../../LeanTheory/Design/EnvZDrivenFree.lean).

## Chemical and concentration comparisons

For R≥35E and P≥0.24R, it suffices that

    18h[m(P+E)+O(z+h)] ≤ mz².

Indeed qz≤(F+m)t≤m(P+E)+Oh by the ATP and transfer balances.
This gives 18wh≤z. Also 18h≤E, so 4R+z<18y. If O≤m
and 24hP≤z² then 18(P+2E)≤24P suffices. For O≥m and α≤2
use [225](225_sparse.md) with γ=1/2 and θ=E/(24P) as an upper
bound on h/D₀. Then θm(y+E)≤mE/12≤KE/5.
See [free_flux and free_reading](../../../LeanTheory/Design/EnvZDrivenReading.lean).

For the second line of the theorem, if 16h≤a apply 230 or 231.
Otherwise 32hP≤D₀² implies 256h≤D₀ and z≥0.93D₀.
This gives 24hP≤z². If using the flux alternative then

    18h[m(P+E)+O(z+h)] ≤ (18·9/256+18/96)mD₀² ≤ mz².

See [combined](../../../LeanTheory/Design/EnvZDrivenCombined.lean).

## Example

[loaded_free](../../../LeanTheory/Design/EnvZDrivenLoaded.lean) checks
m=E=1, R=35 and concentrations

    (a,0.5−a,0.1,0.299,25.45,0.1,9.449,0.001),    0<a≤0.001.

Here N=O=0.001, α≤2, 24hP≤z². The conditional fraction is
0.001/(a+0.001). The earlier sparse exit bound of 225 fails at
h/D₀=1/501. Rates vary with a. This is an exact model family.
