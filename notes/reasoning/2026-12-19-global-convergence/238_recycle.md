# 238. Actual production per available sensor

For positive rates, totals and growth m, write steady pools as
S=z+t, L=a+S, U=p+c, P=y+h. Thus E=L+U+h and R=r+c+P.
Set g=Ft/L and w=(g+O)/m. Here a is ADP-bound EnvZ,
z is free EnvZ and t is ATP-bound EnvZ. The capacity fE of
[237](237_excess.md) uses f=Ft/S. An ADP-bound reserve can make
fE much larger than steady production even with little donor.

**Theorem.** Global asymptotic stability with compact-uniform attraction
from all nonnegative starts follows from

    A ≤ D+F,    2U/S + Ew/r ≤ 0.6,    wh < P.

**Corollary.** It suffices that

    A ≤ D+F,    R ≥ 35E,    P ≤ 0.30R,
    40U ≤ S,    10h ≤ L,    OE ≤ 0.1mP.

There is no lower cutoff on P/R. The abundance and phosphorylation
comparisons are motivated by separate measurements. The ordering of
nucleotide exit rates, small donor and removal occupancies, and slow
catalysis are additional assumptions. In particular OE bounds removal
even if all EnvZ were in the removal complex. This can be restrictive
at slow growth.

## Proof

Use the driven rows of [237](237_excess.md). Take l=g/(D+F),
Z=w+l and b=(C+D+F+m)l/B. The weights are (Z+b,Z,w,w,w).
The free and ATP rows hold with equality. In the ADP row
Aα ≤ (A+m)b + g + ml follows by multiplying by B(D+F)L and
using Cz=(D+F+m)t and Bz=(A+m)a+mh. The slack after
multiplication is CFm(L+h). Thus both |Δr| and |ΔP| are bounded
by wH for H=max|Δh| on a complete core.

For X=max|Δ(a+h)| and V=max|ΔU| retain the restoring term
in the nucleotide contrast proof of 235. Then

    S((A+m)X−AH) + Bz X ≤ Bz V.

If X>H then V>X. The transfer filter gives

    3V ≤ 5[(U/S)(X+V)+EwH/r] < 5[2U/S+Ew/r]V ≤ 3V.

Thus X≤H. At a signed peak of the removal complex, with k the
association rate and Q=N+O+m, this gives (Q+ka)H ≤ kawH.
Since kay=Qh and wh<P, necessarily H=0. The driven comparison
annihilates all rows, and the compact-core argument gives the result.

For the corollary, m w L=Ft+OL=m(P+U)+O(h+L) ≤ m(1.1P+U).
Use E≤1.125L and U≤E/40≤R/1400 to get Ew≤0.55r.
Also wh≤0.11P+0.025h<P.

## Strict separation from the supply bound

For m=E=1, R=35, P=9.45 and 0<u≤0.001 take
(a,z,t,p,r,c,y,h)=(0.92−102u,50u,50u,u,25.55−u,u,9.37,0.08).
The positive rates in recycleRates realize this equilibrium.
Here 16h>a and fE/P>1/(100u), unbounded even at fixed output.
This is a constructed family. The rates vary with u.

## Lean

* [nucleotide_full](../../../LeanTheory/Design/EnvZDrivenNucleotide.lean)
* [recycle_bounds, recycle_input, recycle_split](../../../LeanTheory/Design/EnvZDrivenRecycle.lean)
* [recycle_stock, recycle_global, recycle_pools](../../../LeanTheory/Design/EnvZDrivenRecycleGlobal.lean)
* [recycle_family, recycle_unbounded](../../../LeanTheory/Design/EnvZDrivenRecycleFamily.lean)
