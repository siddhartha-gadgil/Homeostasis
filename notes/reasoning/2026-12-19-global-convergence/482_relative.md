# 482. Three relative rate comparisons

**Theorem** ([relative](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
Take positive rates A,B,C,D,F,b,I,J,K,N,O and E > 0. Suppose

    B ≥ 20 max(A,F),   D+F ≥ 2C,   min(J,O) ≥ 20F,
    R ≥ Y + 63E.

Then at any dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable. Attraction at fixed parameters is uniform
on compact subsets of admissible starts. At positive growth all
nonnegative starts qualify. At zero growth prescribe the totals
and omit the absorbing corner.

This permits arbitrarily rapid ADP exchange independent of catalytic
transfer and removal. The rate comparisons concern ADP capture
relative to ADP release and phosphorylation, ATP turnover relative
to ATP capture, and the catalytic exits relative to phosphorylation.
There is no direct restriction on protein binding or dissociation.
The output threshold still depends on the rates. These are sufficient
inequalities for the model. They are not inferred from a fit.

**Proof.** Put q=F. Retain the estimates of 481. Since B ≥ 20A,
one has 40At ≤ Aa+m(a+h) and mh ≤ qt at equilibrium. When A ≥ q
this gives 39At ≤ (A+m)a and thus 39qt ≤ (q+m)a.
When A ≤ q use B ≥ 20q directly. See [raw_flux](lean/NetSlowCoreBoundaryWindowFastFlux.lean).
Also αA ≤ F/40 by 2C ≤ D+F and 20A ≤ B,
so the [tilt estimate](lean/NetSlowCoreBoundaryWindowMobileShift.lean)
is unchanged. The free sensor estimate now uses
B|Δz| ≤ (166A+43.5q)M ≤ (209.5/20)BM.
