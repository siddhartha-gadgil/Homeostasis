# A necessary transverse instability at a failure

The existence of an arbitrary recurrent trajectory disjoint from the
equilibrium can be strengthened. At any parameters admitting failure
there is an invariant probability on the **unit transverse bundle**
over a compact interior set disjoint from equilibria with nonnegative
average transverse growth. Only one extra tangent vector is needed.
Conversely such a measure implies failure. This gives additional
constraints for a moment argument.

The construction uses the normalized variational equation as in
[Convex computation of maximal Lyapunov exponents](https://arxiv.org/abs/2212.07565)
and the area viewpoint of
[Computation of attractor dimension and maximal sums of Lyapunov exponents](https://arxiv.org/abs/2510.14870).
Here one direction of the area element is already specified by the
flow. We use a basin boundary to obtain the sign without assuming
anything about the form of the recurrent dynamics.

## The measure

Take the eight physical coordinates and restrict variations to the
six-dimensional linear subspace annihilated by both total rows.
Write F for the complete field including growth and J for its derivative.
On $|w|=1,\ w\cdot F=0$ define
\[
 \sigma=w^\top Jw,\qquad
 D=|F|^2,\quad L=F^\top Jw+w^\top JF,\qquad
 \dot w=Jw-\sigma w-F L/D.
\]
The desired measure has $[\sigma]\ge0$. The equation preserves both
constraints. Orthogonally projecting an ordinary tangent variation
onto the complement of F gives the same equation without the term
$-\sigma w$, with the last term evaluated on the projected variation.
Indeed the discarded component is a scalar multiple of F, which itself
solves the variational equation. Normalization gives the displayed flow,
and $\sigma$ is the logarithmic derivative of projected length.

At a failure the positive equilibrium has a nonempty proper open basin
in the connected relative interior of the fixed class, by
[the reduction](04_execution_trace.md). At $m=0$ above threshold,
restrict to the convex open region $W>\delta$ for a small positive
$\delta<I_R-S$ chosen below the minimum on a failing omega set
and below the equilibrium value. The region is forward invariant.
For positive growth use the full relative interior.
The relative basin boundary is nonempty and maps into itself, by
continuity and invariance of basin membership under time shifts.
Its closure B in the compact class is forward invariant and avoids
equilibria. Indeed the positive one is interior to the basin, and in
the closed case the exceptional stationary point has been removed
by the W cutoff.

If every invariant measure on the transverse bundle over B had
strictly negative mean, then for some fixed $T>0$ all transverse
variations there would contract in length by a factor below $1/2$
over T. Otherwise time averaging on increasingly long segments with
logarithmic change at least $-\log 2$ gives the contrary measure by
compactness. A strict bound below $3/4$ holds in a neighbourhood of B
by continuous dependence over this fixed time.

For clarity, take any relative boundary point x and a small vector u
perpendicular to $F(x)$. Flow $x+u$ for time $T+\theta$ so that its
difference from $\phi_T x$ is perpendicular to $F(\phi_T x)$.
At $u=0$ the derivative of the scalar section equation in $\theta$
is $|F(\phi_T x)|^2$ bounded below uniformly on B. Thus the section map
exists on a common small disk with $|\theta|<T/2$ by compactness and
the implicit function theorem, using the smooth field on the whole
affine class for this local construction. Its derivative at zero is
the projected variational map, so it contracts distance to the centre
by at least a factor $3/4$ in the sense $|u_{\rm new}|\le3|u|/4$ on a
uniformly small disk. Iteration follows boundary centres forever at
unbounded times and therefore cannot converge to the equilibrium.
But an arbitrarily small initial disk meets the basin by the local
flow box and invariance of basin membership. This contradiction gives
the measure. Its base support lies in the interior since it contains
only complete orbits and B avoids the exceptional point. Conversely,
an invariant measure with such base support immediately witnesses
failure.

## Polynomial constraints

Multiply the lifted field by D and the measure by $1/D$, renormalizing.
Then the resulting probability $\nu$ satisfies
\[
 \int \left( D F\cdot\nabla_x P+
 (D Jw-D\sigma w-FL)\cdot\nabla_w P\right)d\nu=0,\qquad
 \int D\sigma\,d\nu\ge0
\]
for every polynomial P. On compact sets separated from equilibria
this change is reversible: polynomial invariance implies invariance
for smooth observables by simultaneous approximation of first derivatives
on a box, then apply it to the observable composed with the flow.
Use a smooth cutoff of the field outside a neighbourhood of the support
to make the flow global for this argument.

In addition, for each species j the **D-weighted** marginal variance
has the [uniform lower bound](35_gap.md), since the D-weighted
probability recovers the original invariant measure. Thus a measure
supported solely at stationary points, or concentrated on a single
species level, cannot serve as a witness.
