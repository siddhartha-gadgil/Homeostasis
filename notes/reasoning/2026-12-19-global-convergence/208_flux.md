# 208. Stability from steady fluxes and the distribution of EnvZ

Use the positivity, totals, growth and measured-pool hypotheses of
[207](207_peak.md), including R≥35E and 1/5≤f≤3/10. Suppress stars on
equilibrium species. Write X=a+h, Z=z+t+c, H=Oh, V=Bz,
γ=min(1/2,X/(X+z)). Then

    γ (H + m(fR+E)) ≤ min(V,O Z)

suffices for global asymptotic stability and compact-uniform attraction
on the same admissible starts. This uses the ADP capture flux and
catalytic removal flux with O Z = H Z/h, without a measurement of
noncatalytic dissociation. O Z is a comparison quantity, not the
chemical removal flux. If h≤Z one may replace O Z by H for a simpler
test. If X≤z this last sufficient test becomes

    X (H+m(fR+E)) ≤ (X+z) min(V,H).

See capacity, two_fluxes and minority in
[EnvZFluxBudget](../../../LeanTheory/Design/EnvZFluxBudget.lean).
These are sufficient hypotheses at a single equilibrium, not estimates
of the fluxes from abundance and phosphorylation alone.

## Proof

In fact let P≥Jc+m(t+p+c). Either γ=1/2 or X/(X+z)≤γ≤1/2 works if

    γ P ≤ V,   γ P h ≤ (H+(1+γ)Nh) Z.

The bound on P holds for H+m(fR+E) since Jc=H+m fR. As usual
q=CF/(D+F), K=N+O and T=1/ν=1/q+1/F+1/J.
ATP balance gives q z≤(F+m)t. Since Ft=Jc+m(p+c),
we have qz,Ft,Jc≤P, hence Z≤PT. Thus γq≤B and γ≤(K+γN)T.
At γ=1/2 these imply α≤2 and ν≤2K+N so [204](204_allocation.md)
applies. Otherwise the equalities Bz=Aa+mX and kay=(K+m)h give
σ(y)=X/(X+z)≤γ. Apply the proof of 207 with stock bound γ.
The bound on the excess coefficient now uses the entire cycle time,
γλ≤(K+γN)λT≤KλT+γN, as λT≤1. This avoids replacing T by 1/q,
retaining the time spent in ATP-bound and transfer states.
See stock_identity, flux_time, weighted_turnover and flux_budget in
EnvZFluxBudget and [stock_time](../../../LeanTheory/Design/EnvZStockCycle.lean).

## Strict example at positive growth

At m=E=1, R=35 take

    rates=(205,14,824/15,1,382/15,377/417,1,357/10,230/87,1/10,7/2),
    x=(1,15,30,30,2780,20,696,4)/100.

Here f=1/5 and dilution removes phosphorylated regulator at 50 times
the catalytic flux. We have γ=1/4, γ(H+8)=2.035, V=2.1 and OZ=2.275.
The new test succeeds with α>3, ν>N+2K and N below the growth load.
The turnover, removal, stock, fastCycle and residence time tests fail.
This synthetic example does not estimate in vivo removal or dilution.
See [flux_balances and flux_separation](../../../LeanTheory/Design/EnvZFluxSample.lean).
