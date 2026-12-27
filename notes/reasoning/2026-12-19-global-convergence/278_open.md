# Global attraction persists under joint perturbations

[Robust.open_stability and Robust.compact_radius](lean/RobustLimit.lean)
apply to all eleven positive reaction rates, positive dilution and
two positive supply totals. The subset with global asymptotic
stability, including compact-uniform convergence, is open in all
fourteen parameters. On any compact subset of that stable set,
one positive absolute perturbation radius works simultaneously for
all parameters in the chosen units. This applies even at an equality
in a sufficient rate comparison. For instance, the seven equal rates
in [276](276_six_minima.md) may be varied independently on any
fixed compact family there with strictly positive growth and rates.

This matters when the model parameters are inferred under different
experimental conditions. The theorem gives no numerical error bar
and makes no claim that the uncertainty in a specific measurement
fits inside the neighbourhood. Compactness excludes vanishing rates,
vanishing growth and unbounded totals. The unrestricted uniform
neighbourhood of [151](151_output_cover.md) is stronger in that respect.

## Proof

By the verified all-rate Hurwitz theorem the full Jacobian J at the
reference equilibrium has a positive definite symmetric Lyapunov
matrix P with $J^T P+PJ=-1$. The quadratic mass-action field has
an exact difference formula. The chord equals its displacement
acted on by the Jacobian at the midpoint. By compactness of the
unit sphere the same quadratic form has strictly negative derivative
for nonzero differences of two nearby states at nearby parameters.
A compact core contained there has zero diameter. Otherwise at two
points maximizing the P-distance, complete trajectories through
those points have derivative zero for the squared distance,
a contradiction. See [Robust.small_core](lean/RobustLocal.lean).

All nearby cores lie in one compact box by the totals. From that
box every reference trajectory enters a prescribed small ball
at a common finite time T by compact-uniform attraction. Continuity
of the field on the box and finite-time Gronwall comparison keep
nearby core trajectories close to the reference solutions from
the same starting points until T. Each core point is reached at T
from another core point by completeness. Thus every nearby core
lies inside the region of strict contraction. The complete-orbit
reduction gives global stability. The compact family version follows
by applying the tube lemma to parameter addition.

Replay with `lean/check_area.sh --global` after the local stability
blocks as in [275](275_tube.md).
