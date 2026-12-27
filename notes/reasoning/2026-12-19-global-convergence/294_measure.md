# A common probability measure by separation

[Variation.last_measure](lean/VariationMeasure.lean) upgrades the extrema in
[293](293_extrema.md) to a single probability measure for all quadratic
tests simultaneously. At the original protein totals, let C be the totals
map, V its kernel and P any linear projection onto V. The [compact space](lean/VariationSphere.lean)
of the measure consists of pairs (x,z) over the minimal set T with

$$
\|z\|=1,\qquad zP=z,\qquad zf(x)=0.
$$

For every continuously differentiable scalar w and every v in V,
[the verified integral](lean/VariationQuadratic.lean) is
$$
\int \big(Dw(x)[f(x)]\,z(v)^2
-2w(x)z(v)z(Df(x)v)\big)\,d\mu(x,z)=0.
$$
These are the rank-one weak matrix identities. By polarization they
encode the cross terms too. The probability normalization uses the dual
norm of the Lean concentration space. When passing to a Euclidean matrix
measure, its trace mass may need rescaling. Full support of the projected
measure is a separate assertion.

## Argument

[The space of test derivatives](lean/VariationAverage.lean) consists of
continuous functions g on this compact space such that for some admissible
scalar F of [293](293_extrema.md), its derivative along the lifted dynamics
at any eligible pair (x,z) equals
$\|zP\|^2g(x,zP/\|zP\|)$. The condition is linear. Every such g has
a zero by the extremum argument. In particular this holds for every
linear combination, even though different functions may vanish at
different points.

[Geometric Hahn–Banach separation](lean/VariationSeparate.lean) from the
open cone of strictly positive functions gives a positive functional
annihilating the entire space. Normalize on the constant one and apply
Riesz–Markov–Kakutani. Finally take $F(x,z)=w(x)z(v)^2$. The Jacobian
preserves V by differentiation of the exact mass balance, so both
occurrences of z can be restricted to V before normalization. This
argument avoids a limit of exponentially weighted trajectories.
