# 339. Growth demand limits the sensor available for removal

Use positive kinetics, m≥0, E>0 and a positive equilibrium at the
specified totals. Write P=y+h, Q=R−P, q=CF/(D+F), K=N+O and B for
ADP capture. Fix g≥0.

**Theorem.** Global asymptotic stability and uniform attraction on
compact sets of admissible starts follow if

    qE − mP ≤ g E min(B,K)

and any one of the following holds.

* P,Q≥(9+8g)E.
* R≥35E, 0.20R≤P≤0.30R and g=R/(35E).
* R≥35E, 0.24R≤P≤0.30R and g=1.2R/(35E).

The first case is [demand_pool](lean/ResidenceDemandPool.lean), the
other two are [demand_band](lean/ResidenceDemandBand.lean). At positive
growth allow all nonnegative starts. At zero growth use the fixed totals
and the usual stationary boundary exception.

At R=35E and 24–30 percent phosphorylation this allows productive ATP
capture up to mP/E+1.2 min(B,K). The subtraction measures how much
of a theoretical upper bound qE on phosphate supply is already required
to replace diluted OmpR-P. It uses the pooled measurement directly.
It does not require ADP release or regulator binding measurements.
The upper bound need not be attainable. Raising growth may change the
measured P, so this does not establish monotonic stabilization in m.
No joint calibration of the hypotheses is assumed.

**Proof.** At equilibrium Ft=m(P+p+c)+Oh and (D+F+m)t=Cz,
so mP≤qz. With X=a+h and β=X/(X+z) we have

    β q E = qE − qz E/(X+z) ≤ qE − mP.

See [demand_free and demand_stock](lean/ResidenceDemand.lean).
Thus βα≤g and βν≤gK, where α=q/B and ν=1/T≤q. Since h≤X
and min(y,r)≥min(P,Q)−E, the first assertion follows from [337](337_weighted_pools.md).

For the other two use γ=min(1/2,β). With the notation of
[338](338_exchange.md) we have γα≤g and γ≤gKT. Consequently

    γ(b+e) ≤ γb+γλ/K ≤ g(b/α+λT) = g(1−w).

See [stock_budget](lean/ResidenceStockBudget.lean). The potential
exists since αX≤2γαE≤2gE≤y. This is where the new proof permits
large α. Use S=R/35 and Z=2 or 2.4 respectively in the same
[width and endpoint argument](lean/ResidenceExchangeBand.lean)
at [scale S](lean/ResidenceExchangeScale.lean).

**Example.** [Lean](lean/ResidenceDemandExample.lean) verifies
a synthetic instance with m=E=1, R=35, P=8.5, B=K=0.9, h=99a,
α>10, ν>10K and γα>1. Thus the test of 338 and the unit budget
of 209 both fail, as does 16h≤a. The equilibrium is globally stable.
