# 332. A comparison of ADP release flux with catalytic removal

Assume the stimulated band of [307](307_bottleneck.md). Rates are
positive, growth m is nonnegative, E>0, R≥35E, and there is a positive
equilibrium on the prescribed totals with 0.24R≤y+h≤0.30R. Here a is
ADP-bound EnvZ outside the removal complex and h is the complex.
Use K=N+O and T=(C+D+F)/(CF)+1/J. Choose M>0 with MT≥1, for
example M=1/T, F or J.

**Theorem.** Global asymptotic stability with attraction uniform on
compact sets holds on the admissible domain if

    M ≤ K,      Aa ≥ Oh + M(a+h).

For positive growth all nonnegative starts are allowed. At zero
growth the fixed totals and stationary boundary exception apply.

The second condition compares the equilibrium flux of ADP release
with the removal flux plus the product of the ADP stock and a rate
from the phosphate delivery branch. Equivalently the fraction h/(a+h)
is at most (A−M)/(A+O). There is no fixed upper bound below one on
this fraction. For M equal to F or J, A≥2M+O and h≤a suffice with
M≤K. The general comparison uses no association rates once this
fraction is measured. It adds kinetic hypotheses to the abundance
and phosphorylation band, which is motivated by separate experiments.
The result complements the test with no further rate comparisons 16h≤a of
[274](274_free_contrast.md).

## Proof

At equilibrium Jc≥m(y+h)≥8mE and Ft≥Jc. Since Cz=(D+F+m)t,
we have 8mET≤z+t+c≤E, hence 8m≤M. In 307 use H=ky rather than
its upper bound k(y+h), so Ha=(K+m)h. Put P=HO/(AK),
S=(K+H)/(AK), e(M)=max(0,(O+M)/K−1). Then P≤1 since mO≤MK
and (O+M)h≤Aa. Also

    Aa(P+MS)=Ma+(1+m/K)(O+M)h ≤ (9/8)Aa.

As e(M)≤1 we obtain P+MS+e(M)≤17/8. Repeat the interpolation
in 307 to get z₀+(9/8)w≤17/8, with z₀ the potential coefficient
plus its exit correction and w the waiting fraction. The remaining
transfer inequality is 4w/(2+w)≤11/40+(9/8)w. Multiplication by
40(2+w) leaves 45w²−59w+22≥0. This proves the required 2.4 bound
and gives the same stability conclusion.

## Exact family

Take m=E=1, R=35 and 0<u≤0.00001. In species order (a,z,t,p,r,c,y,h)
take

    (u,0.0002−u,t,0.9996−t,26.5999,0.0001,8.3999,0.0001),
    t=9.4005499/9.5.

Use F=8.5, O=8.499, N=0.001, A=8.5+0.0016999/u. The other
positive rates are specified in releaseRates. The theorem applies
at M=F with both comparisons at equality. The ratio h/a is unbounded,
the phosphorylation fraction is 24 percent and the competition ratio
exceeds 4900. Every M with MT≥1 has M≥8.49, and the former 2.1
test of 307 fails even at 8.49. This comparison concerns the former
constant. The family is synthetic and A grows without bound.

## Lean

See [fraction_bound and interpolate](lean/ResidenceFraction.lean),
[observed](lean/ResidenceIndependent.lean), [supply_floor and flux_budget](lean/ResidenceFlux.lean),
[release_flux and half_stock](lean/ResidenceRelease.lean),
[release_family](lean/ResidenceReleaseFamily.lean) and
[release_outside and release_unbounded](lean/ResidenceReleaseOutside.lean)
in GlobalEnvZ.Residence.
