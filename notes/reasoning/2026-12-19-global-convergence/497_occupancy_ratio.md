# 497. Uniform low ATP occupancy ratio with arbitrary remaining kinetics

**Theorem** ([low_occupancy](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean)).
Fix positive totals E,R and all nine other positive rates. There
exists ρ > 0 such that for all positive ATP capture and dissociation
rates C,D with C/(D+F) ≤ ρ and every dilution m ≥ 0 the positive
equilibrium is globally asymptotically stable. At fixed parameters
attraction is uniform on compact subsets of admissible starts.
For m > 0 all nonnegative starts qualify. At m = 0 fix the totals and
omit the absorbing corner.

Thus at any fixed C sufficiently [fast ATP return](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean)
suffices, as does slow capture at any fixed D. C and D can even both
grow without bound. The ratio compares entry to the ATP-bound state
with total exit from it in the absence of dilution. It need not equal
a measured cellular occupancy. The result does not bound convergence
time uniformly.

**Prescribed output** ([prescribed_ratio](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean)).
For any closed interval inside (0,R) one ratio cutoff works for all
its target values y when K = ACF(N+O)/(B(D+F)Oy). As in 496 the
prescription is for the undiluted set point. The general version
[ratio_cutoff](lean/NetSlowCoreBoundaryWindowLowInputTarget.lean)
allows all positive K below a fixed upper bound with Y ≤ Ymax < R.

## Proof changes from 496

Write x = C/(D+F), Q = Fx. The ATP peak bounds are t ≤ xE and
T ≤ xM for the maximal deviation T. Thus Ft ≤ QE and FT ≤ QM.
Use Q in place of C in the donor and complex flux inequalities.
In the driven balance comparison γ(D+F+m) = F gives γC ≤ Q,
so Q ≤ ηO suffices. Keep 100x ≤ ε and x ≤ η for the occupancy
bounds. See [input_bound and balance](lean/NetSlowCoreBoundaryWindowLowInputRow.lean).

At equilibrium Ft* ≤ Qz* and mh* ≤ Ft*. Thus 2Q ≤ B implies
Bz* ≤ 2(A+m)a*. Take 2QA ≤ ηBO and 2Q ≤ ηB. Then
(O+m)h* ≤ Ft* ≤ η(O+m)a*, hence Ky* ≤ η(N+O+m).
Retain the dilution term on the left in the removal comparison.
See [output](lean/NetSlowCoreBoundaryWindowLowInputEquilibrium.lean)
and [removal](lean/NetSlowCoreBoundaryWindowLowInputFree.lean).

The [remaining estimates](lean/NetSlowCoreBoundaryWindowLowInputLimit.lean)
now depend on C,D only through x. The same strict-slack argument
proves a positive ratio cutoff. At fixed K the undiluted output is
x times AF(N+O)/(BKO).
