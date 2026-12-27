# 347. An open set of profiles with no catalytic ceiling

**Theorem.** There is an ε>0 such that for any positive rates, growth
m>0 and positive totals, a positive steady profile that is a positive
multiple of a vector within ε in sup norm of (1,2,5,10,597,3,199,1)
is globally asymptotically stable provided

    O ≤ 80m   or   D+I+N ≤ 12m.

Here I is transfer dissociation (U in the paper). Attraction is uniform
on compact sets of nonnegative starts at each fixed parameter choice.
See [Wide.cone](lean/NetCoupledCone.lean). This extends [346](346_coupled.md)
to nearby concentration ratios and all common concentration scales.
The same tolerance works even as O/m tends to infinity. The theorem
does not quantify ε or establish an experimental range of release
rates. Neither the regulator phosphorylation fraction near 25 percent
nor relative protein abundance alone specifies the required profile.

## Proof

Use [343](343_profile.md) for O≤80m. Otherwise keep the thirty tests of
346 but adapt the quadratic storage to the profile. Denote the unscaled
steady profile by p=(a,z,t,d,r,c,y,h), where d is free phosphorylated
EnvZ. Set R=r+c+y+h, x=a+h, G=a+(1−l)h, l=A/(A+m). In deviation
coordinates (X,Y,U,C,H,W) use the normalized velocity with first
component X'/(A+m) and the other five unchanged. The exact formulas
are [flow](lean/NetCoupledEdge.lean) and [translate](lean/NetCoupledFlow.lean).

The singular test uses the pure O generator (0,1,0,0,0) at the
free-regulator vertex (0,R). Denote its normalized linear map by B.
At every positive p the following vectors satisfy Bn=0 and uᵀB=0.

    n = (x,x+z,x+z+t,c,h,−r−c)
    u = (x,xG/h,0,xar/(hR),xay/(hR),x(a(r+c)/R−G)/h).

These identities are checked in [NetCoupledEdge](lean/NetCoupledEdge.lean).
Retain the leading four-by-four block of the five-by-five matrix from
346. Choose the last column and row symmetrically so that
P=diag(1,M) sends n to u. The first four equations on M determine
the four off-diagonal entries, then the last determines its diagonal
entry, dividing by −r−c each time. This choice is continuous and
recovers both central lists, see [fit and at_sample](lean/NetCoupledFit.lean).
As in 346 the actual storage uses O/(A+m) in its first position.

Consequently −(Pv)ᵀBv is invariant under translation along n. For the
two singular tests add W² to the form. Nonnegativity of the augmented
form suffices since every such line meets W=0, see
[quotient](lean/NetCoupledShift.lean). Leave the other tests unchanged.
At the center all thirty resulting forms dominate 10⁻¹¹ times the sum
of squares of the six coordinates by [exact decompositions](lean/NetCoupledGap.lean).
This is a margin in the state deviations, not a profile tolerance.

[Continuity](lean/NetCoupledCont.lean) and the [tube lemma](lean/NetCoupledTube.lean)
on the compact unit sphere give one [neighborhood](lean/NetCoupledAround.lean)
where all tests pass. [Interpolation](lean/NetCoupledRegion.lean)
in the free regulator triangle and release rates, then in
[l](lean/NetCoupledEndpoints.lean), gives the dissipation estimate.
[Common scaling](lean/NetCoupledScale.lean) divides the two current
free regulator concentrations by the same factor as the profile.
Averaging as in 346 contradicts any stationary witness to failure.
