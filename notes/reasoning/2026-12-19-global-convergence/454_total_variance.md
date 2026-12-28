# Variance in one species controls total variance

[Eight.total_variance](lean/NetSlowCoreBoundaryTotalVariance.lean)
completes [35](35_gap.md). On each compact physical parameter range
there is a common finite K>0 such that for every invariant probability
on a prescribed total class and every individual species j,

    ∑ᵢ Var(xᵢ) ≤ K Var(xⱼ).

This includes arbitrary mixtures of equilibria and moving states.
In a stationary ensemble of the deterministic circuit, low variance in
a resolved upstream or downstream species therefore bounds hidden
fluctuations at the same fixed parameters and totals. The theorem does
not calibrate K, pool cells across different parameters or remove
measurement noise.

For each pair i,j there is a line xᵢ−yᵢ=α(xⱼ−yⱼ) containing all
equilibria with y in the class and |α| uniformly bounded. At a single
equilibrium take slope zero. [Two equilibria](lean/NetSlowCoreBoundaryRest.lean)
are possible only at zero growth above threshold. Use the corner as y.
The [difference](lean/NetSlowCoreBoundaryShape.lean) from that corner
in coordinate order (a,z,t,p,r,c,y,h) equals c times

    (a₀,z₀,t₀,−(a₀+z₀+t₀+1+h₀),r₀,1,−(r₀+1+h₀),h₀),

where t₀=J/F, z₀=(D+F)t₀/C, a₀=Bz₀/A, r₀=(I+J)/(bp),
and h₀=J/O. At every closed equilibrium p>0, since p=0 would
force c,t,z,a,h successively to vanish, contradicting E>0.
Thus the ratios of these coefficients are continuous on the compact
closed equilibrium graph, including coalescence at threshold.
This proves the [line bound](lean/NetSlowCoreBoundaryRestLine.lean).

For a uniform class diameter M in individual coordinates and |α|≤L,
the residual from that line is at most (1+L)M and vanishes at rest.
Using yᵢ+α(mean(xⱼ)−yⱼ) as a trial centre yields
[the estimate](lean/NetSlowCoreBoundaryCompareVar.lean)

    Var(xᵢ) ≤ 2L² Var(xⱼ) + 2(1+L)²M² μ{velocity ≠ 0}.

Apply [453](453_variance.md) to the last term, sum over i and take
the maximum over j.
