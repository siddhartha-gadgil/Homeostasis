# 204. Two kinetic tests at arbitrary sensor occupancy

Keep the hypotheses of [203](203_share.md) except that the comparison
m(fR+E)/E≤N may now be replaced by

    ν=CFJ/((C+D+F)J+CF) ≤ N+2K,    K=N+O.

Either comparison together with α≤2, R≥35E, f in [1/5,3/10] gives
global asymptotic stability and compact-uniform attraction for the
admissible starts. See [alternatives](../../../LeanTheory/Design/EnvZShareGlobal.lean).
The second test involves only kinetic rates. It permits slow
noncatalytic dissociation N if the catalytic exit O is fast enough
relative to the turnover ceiling of the transfer branch. It does not
imply the measured phosphorylation interval persists as growth varies.

## Sharing the turnover bound

Take λ and l as in 203. Write w=1+l.p−λ/J and
e=max(0,(λ−N)/K), z=l.a+e. The Poisson equations give

    Jw=(J+I)(l.p−l.c),   0≤l.p−l.c≤w,
    l.a+2λ/ν+2w≤2.

For the second line combine the free and ATP equations with
CF≤2B(D+F), then use 1/ν=1/J+(C+D+F)/(CF). As λ≤ν and
ν≤N+2K we have e≤2λ/ν. Therefore z+2w≤2.
Moreover λp*=(J+I+m)c*(l.p−l.c)≤w(J+m)c*.
The rest of the flux comparison in [202](202_joint.md) gives
v≤(2−z)(m+u)/4. See [allocation and budget](../../../LeanTheory/Design/EnvZShareBudget.lean).

The compact-core width is (1+z)E. For the centered norm the third
option of [Width](../../../LeanTheory/Design/EnvZWeightedNorm.lean)
now permits

    E+2z(E−a*−h*)+2e a* ≤ E+2z(E−h*).

Indeed center the L coefficients on [z−1,z] with allowance z on
the four states outside the ADP branch, allowance e on free ADP
and zero on the removal complex. Use [z−1,z+1] for M.
This recovers the same reduction at h*>E/2 as in 203.
All numerical certificates from 203 now apply to z.

## Exact example

At m=E=1 and R=35 take

    k=(51/4,57,114,1,112,1120/279,1,110,55/34,1,20),
    x*=(.4,.1,.1,.1,27.9,.1,6.8,.2).

Here f=.2 and the load is 8 while N=1. The new ceiling comparison
holds and the earlier explicit tests listed in 203 fail. See
slow_balances and slow_separation in EnvZShareGlobal.
This is a mathematical witness without an in vivo calibration.
