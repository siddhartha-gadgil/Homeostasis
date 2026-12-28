# Planar embedding for all remaining slow-transfer failures

[planar_core](lean/NetSlowCoreThinPlanarCore.lean). Fix the exchange
window P of [389](389_closed_uniform.md). For sufficiently small
effective transfer η, if global asymptotic stability fails at positive
dilution, then on every compact invariant core the map

    state ↦ (u,c),     u=y+h,

is a topological embedding. Here u counts free and removal-bound
OmpR-P and c is the phosphotransfer complex. For every pair on a
core the sensor differences satisfy

    |Δa|+|Δz|+|Δt|+|Δh| ≤ planarSlope(P) η (|Δu|+|Δc|).

Conservation then controls the other species, giving a Lipschitz
inverse on the image. This describes possible recurrent dynamics,
without asserting observability from two measurements during a
transient. The image need not be the whole plane. Exclusion of
cycles and other nontrivial invariant sets still needs a proof.

## Controlling free reactants

By [394](394_free_global.md), I+J, bE and m are O(η). The total
regulator scale bR may be unbounded. Nevertheless
[local_rate](lean/NetSlowCoreThinLocalRate.lean) gives for all
points x,v on the core

    I+J+m+b(r(x)+p(v)) ≤ 4 localSlope(P) η.

If η<J this follows directly from b(R+E)≤I+J. Otherwise
[393](393_cone_global.md) provides a point with br≤2 exitSlope(P)η.
It can belong to a different core, so take the union of the two
[compact invariant sets](lean/NetSlowCoreThinLocalExit.lean).

Use the occupancy comparison of [369](369_no_floor.md) with
G=localSlope(P) η. The important change is to retain β in the
[tilted output estimate](lean/NetSlowCoreTilt.lean). For a midpoint T
of two pooled outputs, βKT≤3P⁵ even when KT diverges. The lag
coefficients sum to at most delayLimit(P). Together with the
mobile bound Z≤freeCost(P)(m+J)E from 394, these facts give the
[availability dichotomy](lean/NetSlowCoreSplit.lean). Either
b(r+c)>G/32 everywhere or b(r+c)<3G everywhere. The known point
with small br and the bound bE≤G/64 rule out the former.
See [local_available](lean/NetSlowCoreThinLocal.lean).

## Two-coordinate projection

In the gap estimate of 393 retain only the four normalized
cumulative sensor rows. Subtract the sum of the squares of
τΔu and τΔc, with τ=planarScale(P) η. The new local bound
controls the derivative of the second projected coordinate.
At a positive maximum, writing D for the largest absolute
normalized row, the [signed sensor derivative](lean/NetSlowCoreThinPlanar.lean)
after removing common dilution is at most −qD for each touching
row, where q=planarRate(P) η. Each scaled projected derivative
after removing dilution has magnitude at most qD/4. This contradicts
stationarity on the pair of complete trajectories. Thus the gap is
nonpositive on every pair. Differencing cumulative rows gives the
[claimed estimate](lean/NetSlowCoreThinPlanarGraph.lean).
