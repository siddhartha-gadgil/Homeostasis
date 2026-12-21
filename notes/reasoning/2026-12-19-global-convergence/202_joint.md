# 202. Global stability without a catalytic flux comparison

## Theorem

Drop Oh*≥my* from [201](201_damping.md). For positive rates, E>0,
m≥0 and a positive equilibrium with prescribed totals, it suffices that

    R≥35E,    1/5≤f=(y*+h*)/R≤3/10,
    α=CF/[B(D+F)]≤2,    m(fR+E)/E≤N,    a*≥E/2.

Global asymptotic stability with uniform attraction on compact sets holds
for all admissible starts. See [occupancy](../../../LeanTheory/Design/EnvZJointGlobal.lean).
The free EnvZ–ADP fraction is still an extra assumption. A lower bound
on the catalytic removal flux relative to dilution is unnecessary.
This matters when phosphatase activity is weak or uncertain.

## How the two dissipative terms work together

Use the notation of 201. At m=0 use the earlier theorem. Take m>0.
The same proof gives λ≤N, v≤m/4, l.extra=0. Write z=l.a≤α≤2.
If z≤47/30 then [198](198_occupancy.md) applies directly with the
actual potential since (1+z)E≤11R/150.

Otherwise B₁=(1+z)E. Let b₀≥0 satisfy c*+y*+h*≤2b₀r*.
Then v≤s(m+u) with s=b₀(2−z). Indeed the free and ATP Poisson
equations imply z≤−α l.p≤−2l.p. The transfer and exit equations give
λp*=(I+J+m)c*(l.p−l.c)≤(1+l.p)(J+m)c* where I denotes transfer
dissociation here. Now Jc*=m(y*+h*)+Oh* and Oh*≤uy*. See
[transfer](../../../LeanTheory/Design/EnvZJointTransfer.lean).

Write I again for the input σ(X+L), 0≤σ≤2. Put

    d=2sm/(1+4s),   w=u+d,   j²=s(1+4s).

Then 2v²≤mw j² since v²≤s²m²+2suv and v≤m/4.
Combine the removal inequality at zero m and v with

    d I² ≤ 4d(1+4s)L² + 2mX²,
    2mX²+4vXZ+w j²Z² ≥ 0.

This gives w I² ≤ 4w(1+4s)L²+w j²Z²−2(X²)'.
Thus q=B₁+12sE suffices since

    (1+4s)B₁² + j²(3(B₁+E)/2)² ≤ q²

for 2E≤B₁≤3E. See [joint and cost](../../../LeanTheory/Design/EnvZJointEnergy.lean).
Apply [certified](../../../LeanTheory/Design/EnvZSectorGlobal.lean)
with ρ=1/3, c=1.012. For f≤0.23 take b₀=1/6. Then q≤3.44E,
y*≥6.5E, r*≥26E and the two gain terms are at most 0.53, 0.435.
For f≥0.23 take b₀=0.23. Then q≤3.77E, y*≥7.55E, r*≥24E
and the terms are at most 0.5, 0.484. Both tests are strict.

## Example

Keep m=E=1, R=35 and the equilibrium in 201. In index order take

    (36/5,42,84,1,82,820/279,1,80,14/23,10,10).

Then Oh*=1 and my*=6.9. The earlier explicit tests listed in 201
all fail including the variable-weight return test. See weak_balances
and weak_separation in EnvZJointGlobal. This compares sufficient tests
and makes no claim that the general energy criterion of 201 fails.
