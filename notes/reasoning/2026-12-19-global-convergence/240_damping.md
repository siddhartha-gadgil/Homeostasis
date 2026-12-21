# 240. Catalytic damping when removal dominates dilution of OmpR-P

Use positive rates, growth and totals with a positive equilibrium.
Write S=z+t, L=a+S, U=p+c, P=y+h, E=L+U+h, R=r+c+P,
f=Ft/S, w=(Ft/L+O)/m, β=O/(N+O) and b=βka, where k is
the removal association rate. Quantities in the tests are steady.

**Theorem.** Global asymptotic stability and compact-uniform attraction
from all nonnegative starts follow from

    A ≤ D+F,    R ≤ 1.5r,    wh ≤ r/2,    4U/S + 2Uw/r ≤ 0.6,
    (2f + 2βkR + 2m + 4b) h < (m+b)P.

**Corollary.** It suffices that

    A ≤ D+F,    3E ≤ R,    P ≤ 0.30R,
    3U ≤ h,    20h ≤ S,    8Rh ≤ aP,    Oh ≤ 0.45mr.

The last comparison uses free unphosphorylated OmpR. The flux Oh
can exceed mP even at 30 percent phosphorylation. The ordering and
occupancy assumptions are additional hypotheses. In particular
the comparison with aP limits conditional removal occupancy more
severely at low output. This is an alternative to [239](239_occupancy.md).
It does not imply convergence down to zero growth at fixed kinetics.

## Proof

Use X, Y, H for absolute peaks of deviations of a+h, U, h on a
complete core. As in 239 the one-sided comparison now gives free OmpR
at least r/2 because wh≤r/2. Suppose Y>H. The nucleotide inequality
of 238 implies X≤Y. The transfer bound of 239 then gives

    3Y ≤ 5[2(U/S)(X+Y)+2UwH/r] < 3Y.

Thus Y≤H and X≤H. In particular the ATP comparison gives
F max|Δt|≤2fH.

Write Z=Δ(U+P−βh). The two phosphate balances and the removal
equation give, with y(t) instantaneous free OmpR-P,

    Z' + (m+b) Z = FΔt − βk y(t) Δa + b[ΔU+(1−β)Δh].

Taking a peak of |Z| and using |Δa|≤2H gives

    (m+b) max|ΔP| ≤ (2f+2βkR+2m+4b)H

since |ΔP|≤|Z|+2H. At a signed peak of h displacement, X≤H
implies PH≤h max|ΔP| by the steady complex balance. Therefore
H=0, and the driven comparison and compact-core theorem finish.

For the corollary 24h≤P and P+U≤r/2. Since Ft=m(P+U)+Oh,

    mwh ≤ Ft/20+Oh ≤ 0.4975mr,    U/S≤1/60,    Uw/r≤1/6.

Use Oh≤by, 2fh≤Ft/10 and 2βkRh≤bP/4 for the final comparison.

## Fixed totals and removal flux

For m=E=1, R=35, 0<u≤0.0025 take
(a,z,t,p,r,c,y,h)=(0.5−8u,0.25,0.25,u,35−4201u,u,4194u,6u).
The rates brakeRates give P=4200u, Oh=11. Thus 0<P/R≤0.30
is covered with Oh>mP throughout, and Oh/(mP) exceeds any prescribed
bound as u approaches zero. At 27 percent the losses are 11 and 9.45.
These are constructed model parameters. Several rates change with u.

## Lean

* [brake_stock, brake_output and brake_global](../../../LeanTheory/Design/EnvZDrivenBrake.lean)
* [brake_pools](../../../LeanTheory/Design/EnvZDrivenBrakePools.lean)
* [brake_family, brake_fraction and brake_unbounded](../../../LeanTheory/Design/EnvZDrivenBrakeFamily.lean)
