# 470. An exact obstruction to the arbitrary-rate area criterion

**Theorem** ([obstruction](lean/NetSlowCoreBoundaryExpansionBarrier.lean)).
In reaction order starting from zero, take

    k = (1,20,1,1,1,1,1,20,1,1,20).

No finite family of smooth area weights satisfying the four reset
conditions satisfies the priority test of [468](468_binding_free.md)
for these rates, for any designated exceptional index. In particular,
increasing the number of quadratic forms or changing the metric in
[469](469_open_binding.md) cannot suffice to cover all positive rates.

**Proof.** Use the positive state

    x = (1,1,1,l,r,1,20,1),
    l = 20344813830336567 / 1091097284003435,
    r = 84702589209855353 / 32732918520103050.

At zero dilution the Jacobian at x has independent conservation-tangent
eigenvectors f and v of eigenvalues 4 and −299/150 respectively.
See the [exact vectors and equations](lean/NetSlowCoreBoundaryExpansionData.lean).
The two vectors span an expanding plane. In fact for each admissible
weight W the derivative at (f,v) along the two variational equations is
[301/75 times W](lean/NetSlowCoreBoundaryExpansionGrowth.lean) by the
two homogeneity identities. Every active weight has positive value by
the priority test. At an active weight each binding contribution is
nonpositive by convexity and the reset inequality. The derivative from
the first-order reactions alone must therefore be strictly positive.
This contradicts the priority test, including in the case of a tie
because the other active index cannot be exceptional.

At dilution m the derivative of W is multiplied relative to its value
by 301/75 − 4m, still positive for 0 ≤ m < 301/300. The [same file
proves the state is moving](lean/NetSlowCoreBoundaryExpansionDilution.lean)
for every nonnegative dilution. Thus the example allows instantaneous
amplification of perturbations even during growth. It makes no claim of
experimental calibration or of failure of convergence.

The obstruction concerns a test requiring dissipation at all independent
tangent pairs. A test using only planes containing the actual velocity,
a state-dependent weight, or dissipation averaged along recurrent
trajectories could still work. In particular there is no inference
from this example to instability of the positive equilibrium.
