# Global stability persists through the change from zero to positive growth

[robust_global](lean/NetSlowCoreBoundaryOpen.lean) proves openness of
global asymptotic stability of the positive equilibrium relative to
positive rates, positive totals and nonnegative growth. All eleven
rates and both totals can change simultaneously. In particular, if
global stability holds on a closed supercritical class excluding its
absorbing corner, it persists for every sufficiently small positive
growth rate with balanced replacement, now for all nonnegative starts.
The conclusion concerns convergence to the new steady state. It
does not assert invariant output levels, uniform transient times or
a numerical tolerance.

[Projection](lean/NetSlowCoreBoundaryProjection.lean) proves the
closedness assertion in [35](35_gap.md). Count as failures only
parameters admitting a nonconverging admissible trajectory relative
to the positive equilibrium. On any compact physical parameter range,
these are exactly the projection of the states on complete trajectories
in the compact bundle of [446](446_detector.md). Every failure contributes
a complete trajectory through an omega limit point. Conversely each
such complete trajectory lies on the prescribed class, avoids the
absorbing corner and stays in a compact fiber missing the equilibrium.
It cannot converge there. Compactness of the projection then gives
closedness, even for sequences approaching zero growth.

To see why failure of global stability implies failure of convergence,
suppose every admissible solution converges. On a compact invariant set
with positive critical stock when growth is zero, consider any complete
trajectory. A cluster point in backward time belongs to the same set.
A solution from there enters a local stability neighbourhood of the
equilibrium. Continuous dependence takes arbitrarily early translates
of the complete trajectory into that neighbourhood as well. Stability
then puts the current state arbitrarily close to the equilibrium.
This [basin argument](lean/NetSlowCoreBoundaryBasin.lean) proves every
such invariant set is a subsingleton. The existing isolation theorem
yields [global stability](lean/NetSlowCoreBoundaryObstruction.lean).
The closed subcritical and critical classes lack a positive equilibrium
and are excluded from the failure set.
