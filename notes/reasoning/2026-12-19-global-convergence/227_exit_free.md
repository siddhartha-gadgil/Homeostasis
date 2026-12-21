# 227. Eliminate the chemical exit comparison by splitting at slow removal

Use positive growth m, positive rates, E>0 and the positive equilibrium.
Write X=a+h, γ=min(1/2,X/(X+z)), P=y+h, K=N+O and α=CF/[B(D+F)].

**Theorem.** Global asymptotic stability with compact-uniform attraction
for all nonnegative starts follows if

    35E ≤ R,     0.24R ≤ P ≤ 0.30R,
    64h ≤ a,     γ α E ≤ R/35.

In particular α≤2 suffices for the last comparison. There is no
separate comparison of either chemical exit rate with growth, the
closed set point or a cycle time. At most one in 65 of the ADP-loaded
sensors may hold OmpR-P. This is a stringent sufficient hypothesis,
with no claim of experimental verification. The rate and occupancy
conditions still matter and the equilibrium itself depends on growth.
See exit_free in [EnvZExitFree](../../../LeanTheory/Design/EnvZExitFree.lean).

## Fast side, K≥0.9m

Use scaled_sparse and scaled_peak in
[EnvZSparseRemoval](../../../LeanTheory/Design/EnvZSparseRemoval.lean).
The argument of [225](225_sparse.md) extends to S≥E with 35S≤R.
It requires γαE≤S and
2θm(y+E)≤2θNE+0.4KS for any h/(X+z)≤θ≤1/2.
Indeed scale γ and θ by E/S in the budget, while keeping the
original fractions for the peak estimates. The bootstrap now uses
y≥6S and an upper bound 1.2S times the peak ratio. The split norm
cost is still bounded by (1+b)S with b=2(γ l.a+θe)E/S. Apply the
enlarged gain of [222](222_scaled.md). Here take S=R/35 and θ=1/65,
so 2θ(y+E)≤23S/65<0.36S.

## Slow side, K≤0.9m

The identity kay=(K+m)h and 64h≤a give 64ky≤1.9m.
Also 64y≥15.2R since P≥0.24R and 65h≤E≤R/35. Hence 8kR≤m.
In the notation of [217](217_tilt.md), D≥P−αX−h≥5E
since αX≤2R/35. At equilibrium mD≤Aαa, so Aα≥5m.
See slow and supply.

The independent theorem tilted_global in
[EnvZPoolTilt](../../../LeanTheory/Design/EnvZPoolTilt.lean)
uses 8kR≤m, 6.25k(R+E)≤m, 5m≤Aα. In 217 replace the
weight by exp(−3kD/m), put t=m/(2ks) for closed set point s,
and write θ₀=y/s at equilibrium. Thus θ₀≤t, 10t≤β and
16θ₀≤1. At the weighted peak the effective loss satisfies

    m l ≥ 0.52 m² + 2.8 k a Aα,

using D≤R+E and 15kβR≤Aα. Here a denotes the instantaneous
concentration. Therefore (l−m/2)t>1.4k a β. The output row
bounds the common forcing per unit radius by
1.2k a β(1+θ₀)/(1−θ₀), strictly below (l−m/2)t. The centered
peak argument forces collapse.

## Exact separation

[EnvZExitExample](../../../LeanTheory/Design/EnvZExitExample.lean)
checks exit_separation with E=m=1, R=35, P=9.45, a=0.00985,
h=0.00015 and K=0.02. It has α≤2 and violates 64kR≤m,
the split cycle test of [209](209_complex.md) and the exit
comparison of 225 at its smallest allowed θ. This is a model example.
