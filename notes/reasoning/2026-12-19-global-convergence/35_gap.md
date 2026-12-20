# Uniform fluctuation gap and closedness of the set of failures

Fix arbitrary compact positive ranges of all eleven rates and both
totals and a compact nonnegative range of dilutions. On the prescribed
classes let $\mu$ be invariant and assign zero mass to all equilibria.
There exists a common $\epsilon>0$ such that
\[
                \min_j\operatorname{Var}_\mu(x_j)\ge\epsilon .
\]
The assertion is vacuous if convergence always holds. The important
feature is uniformity over parameter sequences, including through zero
growth. Any failure requires a finite amplitude in **each** species.
The set of parameters admitting failure is relatively closed.

## Proof

Suppose there is a sequence of such measures with parameters converging
to an allowed limit. Pass to a weakly converging subsequence on the
common compact bounding box. The limit is invariant by continuous
dependence at each fixed forward time, and supported on the limiting
class by convergence of the totals.

The limit parameters cannot be closed at or below threshold. Indeed
the [threshold neighbourhood proof](04_execution_trace.md) gives
convergence for all sufficiently late members, hence every invariant
measure there is supported on equilibria. This last implication follows
by bounded convergence applied to distance to the finite equilibrium set.
In the closed problem every boundary point other than the stationary
one immediately enters the interior, by the production argument at a
positive time.

At a positive limiting equilibrium, use the six fixed-class coordinates.
The [Hurwitz theorem](../2026-12-19-growth-stability/05_final_manuscript.md)
and implicit function theorem give a nearby attracting equilibrium
and a common neighbourhood in its basin for all late parameters.
For example use the limiting quadratic Lyapunov matrix centred at the
moving equilibrium. The strict derivative estimate persists on one
small ellipsoid by continuity. Each measure assigns the neighbourhood
zero mass, since points converging to the equilibrium are nonrecurrent
except for that equilibrium. Here and below apply Poincaré recurrence
for the time-one map using a countable base.

For a closed limit above threshold also exclude its boundary equilibrium
uniformly. With W and the set point S as in the boundary proof,
\[
 W'=k\beta a(y-S)+m(E+I_R-W),\qquad y\ge I_R-W .
\]
Choose a fixed small barrier strictly below both $I_R-S$ and $E+I_R$
throughout the tail. Below it the drift is strictly positive at interior
points and the region above the barrier is forward invariant. Such points
cannot recur. Boundary points in the support must lie on complete orbits
so are stationary by the boundary proof, and have zero mass.
Consequently the measures vanish on a common open neighbourhood of
the limiting boundary equilibrium as well.

Thus the limit is supported on a compact interior invariant set disjoint
from equilibria. It witnesses failure at the limit parameters, since no
trajectory in its support can converge to an equilibrium. Conversely
every failure gives such a measure by time averaging on the omega set,
using local attraction and the boundary analysis. This proves closedness.
If a variance tended to zero, one species would be constant on the limit
support, contradicting the [single-species theorem](34_any_species.md).
This proves the gap.

## Quantitative comparison for arbitrary invariant measures

For every j there is a uniform finite K with
\[
             \sum_i\operatorname{Var}_\mu(x_i)
                   \le K\operatorname{Var}_\mu(x_j)
\]
even if equilibrium atoms are allowed. To see this first condition on
the complement of all equilibria when it has positive probability w.
Its contribution to the right variance is at least $w\epsilon$ by total
variance. All terms involving this part on the left are bounded by a
constant times w, using the double-integral formula for variance and
the uniform diameter bound. For pairs of equilibrium atoms only the
closed class above threshold with two distinct atoms needs consideration.
At the positive equilibrium $a,z,t,c,h$ are comparable by the balances,
uniformly on the parameter ranges. The equation
$r=(I+J)c/(bp)$ gives the same comparison for r since p stays bounded
away from zero. Indeed if $p\to0$ then $c\to0$, hence also $a,z,t,h\to0$,
contradicting the lower bound on E. The differences in p and y from
the boundary point are sums of these quantities. Thus a single coordinate
difference controls all differences on this pair. This proves the claim.
