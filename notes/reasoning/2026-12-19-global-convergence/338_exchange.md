# 338. Productive capture and chemical exit at arbitrary ADP release

Use the model and conventions of [336](336_two_pools.md). Let E>0,
R≥35E, growth m≥0, and take a positive equilibrium with the specified
totals. Write P=y+h, q=CF/(D+F), α=q/B, K=N+O. Choose Z=2 or 2.4.

**Theorem** ([exchange_pool](lean/ResidenceExchangePool.lean)).
If 7ZE/2 ≤ P ≤ 0.30R, put W=min(ZR/35,2P/7). It suffices for global
asymptotic stability and uniform attraction on compact sets that

    αE ≤ W,    (α+q/K)E ≤ 2W.

At positive growth allow every nonnegative start. At zero growth take
fixed totals with the stationary boundary exception. At 24–30 percent
phosphorylation W=2.4R/35 for Z=2.4. From 20–30 percent one may
use W=2R/35 for Z=2. The absolute pool formulation also allows lower
fractions when OmpR is sufficiently abundant.

The comparison uses productive ATP capture, ADP capture and chemical
exit from the removal complex. It leaves ADP release, both regulator
association rates and both transfer exit rates free, conditional on
the equilibrium measurements. No resolution of free and bound OmpR-P
is needed. Separate biological observations motivate the ranges but
do not establish these simultaneous hypotheses.

**Proof.** Set S=W/Z and g=W/(2E). Thus E≤S, 35S≤R and
7ZS/2≤P≤10.5S. Write T=1/q+1/F+1/J. By qT≥1 the kinetic
conditions imply α≤2g and 1+B/K≤2g(1/α+BT)
([simple](lean/ResidenceExchangeSimple.lean)). The latter pair
also suffices directly at scale S ([scale](lean/ResidenceExchangeScale.lean)).

Write b for the ADP coefficient of the potential, λ for its rate,
e=max(0,(λ−N)/K), w for its nonnegative transfer waiting term.
Then b/α+λT+w=1. Put X=a+h, γ=min(1/2,X/(X+z)) and H=ky.
The key is to use the same ADP release rate A in both balances.

    Aa ≤ Bz,    KX ≤ (K+H)a,    λ(K+H) ≤ AKb.

Multiplying gives λX≤Bzb, hence γ(b+λ/B)≤b. This prevents the
two contributions to the width from both reaching their independent
worst cases ([link and scalar inequality](lean/ResidenceExchangeCost.lean)).

Indeed set r=λ/B, d=B/K, L=g/α and V=gBT. We have V≥L≥1/2
and 1+d≤2(L+V). For r≤b bound γ(b−r) by L(b−r) and
γ(1+d)r by (L+V)r. For r≥b bound γ(b+dr) by
(L+V)γ(b+r)+(L+V−1)γ(r−b) ≤ (L+V)b+V(r−b).
Either way γ(b+e)≤Lb+Vr=g(1−w)
([budget](lean/ResidenceExchange.lean)).

Thus u=2γ(b+e)E/S satisfies u+2w≤Z. The centered width estimate
gives (1+u)S ([width](lean/ResidenceExchangeWidth.lean)) and the
transfer share is at most (Z−u)/4. Apply the moderate or stimulated
band estimate at total 35S, enlarged to R, and the endpoint criterion
([band](lean/ResidenceExchangeBand.lean)).

**Separation** ([example](lean/ResidenceExchangeExample.lean)).
At m=E=1, R=70 and P=18, the certified synthetic equilibrium has
a=0.01, h=0.30, z=0.27, α>3.8 and 1/T>5K. It violates 16h≤a
and even P<8(1+γα)E, excluding the general free-pool comparison
of 337. The new theorem applies. This separates sufficient tests
without asserting that every earlier criterion fails.
