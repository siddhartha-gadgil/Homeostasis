# A continuous transverse obstruction at fixed supplies

[transverse](lean/VariationArea.lean) proves item 2 of
[156](156_last_failure.md) for positive last growth M. Fix arbitrary
positive rates and supplies. By [fixed_obstruction](lean/VariationFixed.lean),
failure at positive m implies a greatest failing M ≥ m. On **every**
compact invariant set S without equilibria there, one has an entire orbit
y and a variation w tangent to the fixed totals. Write f for the velocity.
Then
$$
 y'=f(y),\quad w'=Df(y)w,\quad
 \sup_{t\in\mathbb R}\inf_{c\in\mathbb R}\|w(t)-cf(y(t))\|<\infty.
$$
At each real t some minor of (f(y),w) is nonzero. All minors are uniformly
bounded. The theorem makes no claim that w itself is bounded.

## Interpolation

[phase_samples](lean/VariationPhase.lean) propagates the initial
variation by the exact differential of the flow. At integer times this
agrees with the sampled chain up to a multiple of f because the
differential transports f exactly. The argument also runs backwards.
On each remaining fractional step the operator norm is uniformly
bounded by compactness. Parallelism at any instant would propagate
back to the origin and then to every sample, where orthogonality would
force every sample to vanish. See [phase_bound and phase_nonzero](lean/VariationQuotient.lean).

## A test on the original concentration variables

Take a continuous real function F(x,w) vanishing at w=0 and invariant
under adding multiples of f(x) to w. Any continuous function of the
state and the minors vanishing at zero area qualifies.
[peak](lean/VariationPeak.lean) takes a maximum of its square on the
closure of bounded representatives. These representatives need no
continuity in time. For each time shift, the same bound holds at a
limit point by continuity of the shifted test and phase invariance.
If the maximum is zero, the original variation works.

Thus if F is differentiable at all transverse pairs over S, at one
such pair its derivative along (f,Df w) vanishes.
[global_of_area_test](lean/VariationAreaTest.lean) gives global
convergence if one can exclude such points on each candidate minimal
set at every M ≥ m where convergence is not already known. F can be
indefinite. No universal choice has been established. Chemically the
obstruction is a perturbation preserving both supplies whose effect
cannot be explained by a change of timing. The construction does
not imply an oscillation or establish that a failure occurs.
