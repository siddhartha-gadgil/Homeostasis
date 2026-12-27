# A critical point test at the original protein totals

[Variation.fixed_obstruction](lean/VariationFixed.lean) takes a hypothetical
failure at positive growth m to a greatest failing growth M at **the same
two protein totals and reaction rates**. This follows by compactness,
using the earlier uniform upper bound and openness of stability. The
continuous adjoint in [292](292_continuous.md) exists at M.

Take any continuous scalar F(x,z) on concentrations and covectors.
Require it to vanish whenever z annihilates every redistribution at
fixed totals. Elsewhere assume differentiability. Then at some positive
nonequilibrium point x of the minimal set and a covector z detecting
such a redistribution, one must have
$$
 z f(x)=0,\qquad DF(x,z)[f(x),-z Df(x)]=0.
$$
Different tests may give different points. This is stationarity along
the dynamics, without requiring the full gradient to vanish.

The [lifted orbit closure](lean/VariationLift.lean) is compact and invariant
in both time directions under the flow and inverse derivative acting on
covectors. Orthogonality extends to it by continuity. Maximize the square
of F on this closure. If the maximum is positive, its maximizer detects a
redistribution and differentiation in time gives the claimed equality.
If zero, F vanishes on the original orbit and one may use its initial point.
[The proof](lean/VariationCritical.lean) needs neither a sign for F nor a
lower bound for the size of the adjoint on the orbit.

[Variation.global_of_test](lean/VariationFixed.lean) gives the converse
use of this obstruction. For each growth rate at least m, either use a
known stability result or produce one such F whose derivative along the
lifted dynamics never vanishes at eligible points. This proves stability
at m. The criterion itself does not supply those tests. The fixed totals
matter when growth is varied with synthesis adjusted to maintain abundance.
