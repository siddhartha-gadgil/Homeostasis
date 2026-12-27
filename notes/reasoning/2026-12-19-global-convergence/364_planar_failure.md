# 364. A planar obstruction at slow catalytic transfer

Use [361](361_slow_certificate.md) for notation. Fix the seven positive
rates A,B,C,D,F,N,O and 0<l≤M. Assume l≤kE≤M, all rates and totals
positive, m≥0, and R>Y at m=0. The closed class excludes the absorbing
point, while at m>0 every nonnegative initial state is admissible.

[Theorem](lean/NetSlowCorePlaneFailure.lean). There are δ,K>0 such that
if J<δ and the global stability conclusion fails, a non-singleton compact
invariant core S exists on which projection to

    (u,c) = (y+h,c)

is a topological embedding. In fact with X=(a,z,t,h), every pair in S
satisfies

    ‖ΔX‖₁ ≤ K J (|Δu|+|Δc|).

[All species](lean/NetSlowCorePlaneGraph.lean) have Lipschitz bounds with
constant 1+KJ by conservation. There is no restriction on b, U, or R
beyond positivity and the closed threshold. The two observables are
pooled OmpR-P and transfer-complex occupancy. The bound concerns
differences between states of the core. It makes no claim that initial
transients are planar or that these observables are easy to measure.

## Locating possible failures

The [high-growth estimate](lean/NetSlowCoreAllPools.lean) in 363 works
unchanged with l₀=min(1,max(m,bE)) in place of min(1,bE): in the branch
m<q₁l₀≤l₀ necessarily bE>m. Hence failure at J<P, with P the positive
cutoff in 363, forces P max(m,bE)≤J.

For any L>0, sufficiently small J makes η and k times the delivery bound
in 361 smaller than its cutoff since η≤J and kJE≤MJ. By the
[contrapositive of 362](lean/NetSlowCorePlaneBounds.lean), failure then
requires U+J<L and bR<L+bE+bH, with H the first output ceiling of 361.
Here bH≤(kH/l)bE and kH depends only on the seven fixed rates.
Consequently [for each ε>0](lean/NetSlowCorePlaneLimit.lean), uniformly
for all sufficiently small J, failure entails

    m+J+U+2b(R+E) ≤ ε.

The lower bound on kE enters only in controlling bH.

## Projecting the core

Write h₀=m+J. Use the second weights of 361 and C₀=WV/T from 363.
For Mh₀≤1 the same maximum arguments give y≤H and Z≤C₀h₀E. Put

    Q=1/(2W),   T₀=(4V+2(2w+f)MC₀)/Q,   λ=T₀h₀.

Choose ε small enough that Mε≤1, T₀ε≤T, 8ε≤Q and 8T₀εO≤QT.
This is the [range estimate](lean/NetSlowCorePlaneRange.lean).
With D the weighted absolute difference of X, maximize

    D²−(λΔu)²−(λΔc)²

on pairs of core states. At a positive maximum, λ|Δu| and λ|Δc| are
each at most D. Use the signed linear support F of D as in 361.
Writing ∂ for time derivative plus m on linear differences, the
[three inequalities](lean/NetSlowCorePlaneForces.lean) are

    ∂F ≤ −QD,    λ|∂Δu| ≤ QD/4,    λ|∂Δc| ≤ QD/4.

Indeed 2VJ≤Qλ and 2(2w+f)ka≤Qλ handle the sensor forcing. The pooled
equation costs at most (J+λO/T)D. For the [complex](lean/NetSlowCorePlaneRows.lean)
use λ‖ΔX‖₁≤D and expand the product difference to bound the cost by
(U+J+2b(R+E))D. Half the derivative of the supported difference of
squares is then at most −QD²/2 minus m times the gap, a contradiction.
Thus [the gap is nonpositive](lean/NetSlowCorePlane.lean) and the slope
is at most λ/T≤(T₀/T)(1+1/P)J. Compactness and injectivity give the
embedding. The earlier compact-core criterion supplies a non-singleton
core under failure.

The result does not exclude a cycle or prove a sign for planar
divergence. Extending a vector field off the projected compact set
with the required sign remains a separate step.
