# Global stability from ADP exchange and catalytic times at all protein totals

Use physical rates as in 40, with positive growth m. Put

    P = max(FJ/(F+J+m), JO/(J+m)),   Q = max(O,P−m).

**Theorem.** For positive kinetics and totals, if

    2(AQ+BP) ≤ m²,

the positive equilibrium is globally asymptotically stable from all
nonnegative starts with uniform attraction on compact sets at fixed
parameters. In particular it suffices that

    2(A+B) max(O,min(F,J)) ≤ m².

Both tests are independent of ATP capture and release, both association
rates, both complex dissociation rates and the protein totals. Thus
slow ADP exchange can guarantee convergence to a steady state even when
a catalytic step is much faster than growth. The FJ term reflects two
serial steps and dilution. High rates of either autophosphorylation or
transfer catalysis alone do not imply rapid delivery. This is a prediction
for the growing model, with no claim of experimentally established rates
or of invariance of the equilibrium output under growth.

For instance take O=10m, A+B ≤ m/20, and either F or J at most 10m.
The simple test applies at any speed of the other step. Neither test
from 283 and 284 works for any weight. In 283 the final bound is at
least O+(t−1)(A+B)>m, and 284 requires O/(1−t)≤m with 0≤t<1.
See RadiiGlobal and RadiiComparison (Lean namespace
GlobalEnvZ.Width.Radii, theorems all_totals, bottleneck and separation).

## Proof

Use the first six reaction coordinates of 40. Set X=Δ(a+h), label
coordinates 1 through 6, and choose u₂=0. The six drifts before common
translation and dilution are

    H₁ = C(u₄−u₁−X)+D(u₂−u₁),     H₂ = F(u₁−u₂),
    H₃ = br*(u₂−u₃)+bp(u₆−u₃)+I(u₄−u₃),    H₄ = J(u₃−u₄),
    H₅ = ka(u₄−u₅)+N(u₆−u₅)+ky*(u₆+X−u₅),  H₆ = O(u₅−u₆).

Here r*, y* are equilibrium concentrations, a,p are current free
ADP-bound and phosphorylated EnvZ, and I denotes transfer dissociation.
Differences have derivative Hᵢ−Hⱼ−m(uᵢ−uⱼ), and

    X' = B(u₄−u₁)+A(u₅−u₆)−(m+A+B)X.

Set M=P/m, L=Q/m, d=F/(F+J+m). The six radii are

    w = (M+1, M+d, max(M+d,L), M, L+1, L).

We have M≤L+1, F(1−d)≤m(M+d), J(max(M+d,L)−M)≤mM
and O≤mL by substitution (RadiiGlobal.criterion).

On a nonempty compact invariant core let s be the largest of |X|
and all (uᵢ−uⱼ)/(wᵢ+wⱼ) over the core. Suppose s>0. At a maximizing
pair choose c=uⱼ+wⱼs. Each node lies in [c−wₗs,c+wₗs]. Every upper
endpoint satisfies Hₗ≤mwₗs. For nodes 1,3,5 the drift is nonpositive,
so the bound is strict. For nodes 2,4,6 use the three rate inequalities.
Equality forces the preceding node to reach its upper endpoint too,
where the bound is strict. Reflect all signs for lower endpoints.
Thus some maximizing pair has strictly negative derivative, impossible
on a complete orbit. This also excludes pairs tied with |X|.

At an absolute peak |X|=s the derivative vanishes, so

    (m+A+B)s < [B(2M+1)+A(2L+1)]s ≤ (m+A+B)s.

Consequently s=0. The coordinates determine the equilibrium on fixed
totals. Isolation of compact cores gives global stability as in 283.
RadiiFaces, RadiiGap, RadiiLift, RadiiCore and RadiiGlobal formalize
these steps, including equality and compact attraction.
