# 239. Convergence with fast catalysis and finite removal flux

Use positive kinetics, growth and totals. At a positive equilibrium
write S=z+t, L=a+S, U=p+c, P=y+h, E=L+U+h, R=r+c+P and
w=(Ft/L+O)/m as in [238](238_recycle.md).

**Theorem.** Global asymptotic stability and compact-uniform attraction
from all nonnegative starts follow from

    A ≤ D+F,    R ≤ 1.5r,    wh < P,    4U/S + 2Uw/r ≤ 0.6.

**Corollary.** Sufficient conditions are

    A ≤ D+F,    R ≥ 3E,    P ≤ 0.30R,
    20U ≤ S,    h ≤ 0.4L,    Oh ≤ 3mP/8,    OU ≤ 3mP/8.

The last two comparisons replace a test on OE in 238. Oh is actual
catalytic phosphate loss. OU compares the donor population with the
same scale, although donor does not catalyse removal. Thus fast
turnover of a sparsely occupied complex can coexist with convergence.
The donor and removal tests and nucleotide ordering remain additional
assumptions beyond the measured abundance and output ranges.
The criterion still restricts removal relative to dilution.

## Proof

For the five driven rows of 238, use signed maxima instead of absolute
maxima. Replace H=max|Δh| in the upper comparison by h, since
−Δh≤h. At a positive excess the maximizing row is stationary and
all the previous upper estimates hold. In the last row the extra
diagonal loss is favorable because a positive excess there implies
positive displacement. Consequently r−r(t)≤wh. The hypotheses
give P≤r/2, so r(t)≥r/2. Also r(t)≤R≤1.5r and

    |Δr| ≤ V = min(wH,r/2).

Write X=max|Δ(a+h)|, Y=max|ΔU|, T=max|Δt|, q=U/S.
As in 238, X>H implies Y>X. Let d=J/(br+I+J+m) and G=dbr.
At the maximum of p(t)+(1−d)c(t) the floor on free regulator
gives (m+G)(p(t)+c(t))/2 ≤ F t(t). The maximum dominates
every free donor concentration. Since (m+G)U=Ft and
FT≤(m+G)q(X+Y), we get

    p(t) ≤ B = 2U + 2q(X+Y).

Thus the input BV/r to the transfer filter is at most
2UwH/r+q(X+Y). If X>H then

    3Y ≤ 5[q(X+Y)+BV/r] < 5[4q+2Uw/r]Y ≤ 3Y.

Therefore X≤H. The signed removal peak and recovery now work as in 238.

For the corollary Ft≤m(1.375P+U). Hence Uw≤0.44375P+0.05U
and wh≤0.925P+0.05h, using U/L≤0.05 and h/L≤0.4.
With U≤E/21 and R≥3E one gets r≥2R/3 and Uw≤0.2r.

## Simultaneously unbounded rates

Take m=E=1, R=35, P=9.45 and 0<u≤0.001. Set
(a,z,t,p,r,c,y,h)=(1−104u,50u,50u,u,25.55−u,u,9.45−2u,2u).
The rates turnoverRates give O=1.5/u, Oh=OU=3 and
fE/P>1/(100u). Both O/m and fE/(mP) exceed any prescribed
bound simultaneously. This family changes several rates together.

## Lean

* [upper_rows and recycle_floor](../../../LeanTheory/Design/EnvZDrivenFloor.lean)
* [donor_deviation, bounded_split, occupancy_stock and occupancy_global](../../../LeanTheory/Design/EnvZDrivenOccupancy.lean)
* [occupancy_pools](../../../LeanTheory/Design/EnvZDrivenFluxPools.lean)
* [turnover_family and turnover_unbounded](../../../LeanTheory/Design/EnvZDrivenFluxPoolsFamily.lean)
