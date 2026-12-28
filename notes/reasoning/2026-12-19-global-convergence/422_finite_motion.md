# Motion at bounded removal association

Consider failures in the windows of [421](421_delay_global.md), with
R/E tending to infinity and KE bounded above. No ATP comparison is
needed for this reduction. Here K is the removal association rate.
The [scaled equilibrium and displacement](lean/NetSlowCoreAbundantFiniteBox.lean)
remain bounded. The scarcity theorem gives a strictly positive lower
bound on KE. We retain K times the equilibrium concentrations, using
the complementary pool for free regulator, as well as KE, the release
rate N and K times the displacement scale M.

[Extraction](lean/NetSlowCoreAbundantFiniteSystem.lean) gives the five
pooled equations, both conserved deviations and the following
[additional differential equation](lean/NetSlowCoreAbundantFiniteReaction.lean)
on a normalized path defined for all real time. Write a,y,h for
deviations of ADP-bound EnvZ, free OmpR-P and their complex. Use
a₀,y₀,h₀ for limiting K-scaled equilibrium concentrations and
ρ for the limit of KM. Then

    h' = (y₀+ρy)a + a₀y − (N+O+m)h.

Here y₀+ρy ≥ 0 and [a₀ is strictly positive](lean/NetSlowCoreAbundantFinitePositive.lean).
Indeed a₀=0 would force h₀=0 by the steady binding equation, and
the steady inventory estimate would then force KE to tend to zero.

[Motion](lean/NetSlowCoreAbundantFiniteMotion.lean) follows even if
ρ=0 or m=0. If all six derivatives vanish, orient the deviations so
free EnvZ is nonnegative, keeping y₀+ρy fixed as a coefficient.
A strictly positive free EnvZ deviation forces a>0 and h<0 by the
pooled balances. The binding equation then forces y<0, contradicting
phosphate balance. Zero free EnvZ forces a=h=0 and hence y=0, and
every deviation vanishes. This contradicts normalization at time zero.

A proof excluding bounded moving solutions is still required.
