# 243. ADP release without an assumed bound on peak ADP occupancy

Use the positive rates, totals, growth m and equilibrium notation of
[241](241_joint.md). Put S=z+t, U=p+c, P=y+h, L=h+2U. Write A for
ADP release, B for ADP capture, C for ATP capture, D for ATP release,
F for autophosphorylation, k for removal association, N for dissociation,
O for catalytic removal and Q=N+O+m.

**Theorem.** Global asymptotic stability with compact-uniform attraction
from all nonnegative starts follows from

    R≥35E,     P≤0.30R,     60L≤S,     8RL≤aP,

and any one of

    F≤8A,      O≤350A,      6Oh≤AR,     Oh<0.25mR,     αa≤0.24R,

where α=CF/[B(D+F)]. The first two alternatives compare chemical
exit rates directly. Either one dispenses with both nucleotide
capture rates in the test. The sensor pool comparisons still depend
on the full kinetics. The two abundance and output ranges have
separate experimental motivations. Neither the rate alternatives
nor the two small occupancy assumptions are claimed as measured.
Compared with [242](242_relative.md), there is no required ceiling
on the ratio of peak ADP stock to steady free ADP-bound EnvZ.

## Signed nucleotide extrema

The objective is r(x)≥r/2 on each compact core. This suffices by
relative_of_floor from 242. Write X for the maximum of a+h, H
for the maximum of h. Steady balance and 7Rh≤ay imply 7kR≤Q.
At the maximum of h this gives 8H≤X.

Let Z=C(a+h)−Bt, d=D+F+m. Use the signed maximum of Z. At
the maximum of a+h,

    (A+m+B+C) X ≤ max Z + BE + AH.

At the maximum of Z use the appropriate identity below,

    (∂+d) Z = C(D+F−A)(a+h)+AC h,
    (∂+A+m) Z = B(D+F−A)t+AC h.

If A≤D+F these give

    [0.875(A+m)(C+d)+Bd] X ≤ BdE.

Now Bz=(A+m)a+mh≤1.04(A+m)a, E≤S+1.2a and dS=(C+d)z
at equilibrium. Thus X≤1.2a. If αa≤0.24R then αX≤0.29R,
so potential_floor from 241 applies.

If A≥D+F the second identity gives max Z≤CH, hence
0.875CX≤BE and αX≤1.2E. This estimate also holds on the
stationary singleton.

## Three ways to obtain the regulator floor

For Oh≤0.25mR, use the one-sided comparison of 239 at any A.
Indeed w=(Ft/(a+S)+O)/m gives wh≤r/2 by 60h≤S,
Ft=m(P+U)+Oh and r≥0.65R.

For Oh≥0.25mR and A≥D+F use αX≤1.2E. If y≥1.2E the
compensated output potential of [207](207_peak.md) exists.
Its rate λ satisfies λE≤m(y+E)≤2(N+O)E. Its sensor part lies
between −E and αX+2E≤3.2E. The pool_core_width estimate gives
|Δr|≤5.2E, sufficient for the floor.

If y≤1.2E then the phosphate potential D₀ of 241 satisfies
D₀*≤2.2E and kβay≥Oh, β=O/(N+O). Thus Aα≤2kβy by
the steady identity. At a positive maximum of D₀ the instantaneous
free output is at most 2y, giving D₀≤3.4E everywhere. Consequently
R−r(x)≤3.4E+1.2E+E and the floor follows again.

## Exit rates

It remains to ensure αa≤0.24R when Oh≥0.25mR.
We have (A+m)αa≤(F+m)t≤m(P+E)+Oh. If F≤8A use t≤E.
If 6Oh≤AR use mR≤4Oh and E≤R/35. Both imply the desired
bound. Finally 2100h≤R so O≤350A suffices for the flux comparison.

## Separation at high ATP occupancy

Take m=0.001, E=1, R=35 and 0<u≤0.0001. The rates releaseRates
give F≤8A and

    (a,z,t,p,r,c,y,h)=(500u,5u,1−512u,u,25.55−u,u,9.45−5u,5u).

Then P=9.45, Oh=1 and αu>0.004. Thus competition is unbounded
at fixed output and flux. Both specific stock ceilings in 242
exceed 1.8a throughout. Several rates vary with u.

## Lean

* [complex_ceiling, signed_ceiling and ceiling_cases](../../../LeanTheory/Design/EnvZDrivenCeiling.lean)
* [wide_floor, narrow_floor and modest_floor](../../../LeanTheory/Design/EnvZDrivenFastFloor.lean)
* [release_global, release_test and release_rates](../../../LeanTheory/Design/EnvZDrivenRelease.lean)
* [release_family and release_unbounded](../../../LeanTheory/Design/EnvZDrivenReleaseFamily.lean)
