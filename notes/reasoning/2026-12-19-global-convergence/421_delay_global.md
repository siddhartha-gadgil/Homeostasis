# Global stability without transfer rate bounds in regulator excess

[strong_abundant_global](lean/NetSlowCoreAbundantDelayGlobal.lean).
Use P and the admissible initial data of [419](419_instant_energy.md).
For a positive cutoff H(P), the three conditions

    R/E ≥ H,    KE > H,    3CF ≤ 2(D+F)(C+D+F)

imply R>Y and global asymptotic stability of the positive equilibrium,
with compact-uniform attraction for every growth rate and arbitrary
positive b,I,J. Here R is total regulator and K is the association rate
for the removal complex. The comparison holds in particular if C≤F or
F≤2D. Equivalently C(F−2D)≤2(D+F)², so when autophosphorylation
is faster than twice the reverse nucleotide transition, a sufficiently
small nucleotide binding rate still suffices. There is no comparison
with the catalytic removal rate or mandatory dissociation fraction.
The abundance and binding thresholds are existential and have not
been calibrated to a strain.

## Connecting the two-sided energy certificate

Pass to a hypothetical limit by [418](418_moving.md). The inequality
on C,D,F survives by closure, and [419](419_instant_energy.md)
forces ℓ>0. Use R=CF **only in the following calculation**, as in
[420](420_delay_energy.md). Write s=∂+m, H=p+c, T=Ft, G=D+F.
The two [transfer equations](lean/NetSlowCoreAbundantDelayFilter.lean)
give

    sH=T−j,   H=ℓ(1+τs)j.

For τ>0 set j=σc/τ and use ℓσα=τ. At τ=0 the last pooled equation
forces c=αH and σc=0. Take j=H/ℓ in that case. These identities give
(1+ℓs+ℓτs²)j=T. Also sz=Aa−(B+C)z+Dt+j and st=Cz−Gt. This
provides two derivatives of T. For τ>0 recover j' from H and j.
For τ=0 differentiate H/ℓ. In either case j has three derivatives.
All are [continuous readings](lean/NetSlowCoreAbundantDelayRead.lean)
of the state, without differentiating either free binding partner.

With U=R(z+t+H) and M=s(s+C+G)+R the [remaining identities](lean/NetSlowCoreAbundantDelayClose.lean)
are

    U=(s+C+G)T+RH,   sU=MT−Rj,
    ARa=MT−Rj+B(s+G)T,    −Rd'=MT+OU+R(Oa+md).

Thus [420](420_delay_energy.md) applies. The free sensor deviation
and all six readings vanish. The balances and totals force z,t,H,c,h
to vanish. Finally y'=−my and the zero-growth link of 418 force y=0.
This [contradicts motion](lean/NetSlowCoreAbundantDelayExclude.lean).

This handles strong removal binding with both finite and vanishing
transfer times. The general high-abundance assertion in
[127](127_finite_abundance.md) includes bounded KE, still separate.
