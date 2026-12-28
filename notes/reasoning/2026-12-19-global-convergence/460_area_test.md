# 460. A weighted area test and an obstruction at moderate phosphorylation

## The sufficient condition

Use F,J,D,σ,G and the Euclidean transverse section of
[458](458_moment_law.md). Take a continuously differentiable real
function W(x,v) homogeneous of degree two in v and unchanged by adding
any multiple of F(x) to v. For example one can use a quadratic form in
the minors of F and v with concentration-dependent coefficients.
Write H = (F,Jv). At every nonnegative state on the prescribed totals
with F nonzero and every allowed unit transverse direction require

    W > 0,     dW[H] ≤ 0,     dW[H] = 0 implies xᵢ = r.

Here i and r are one fixed species and reference. Then global asymptotic
stability follows on the admissible domain, with the usual supercritical
restriction at zero growth. See [moving_safe](lean/NetSlowCoreBoundaryAreaSafe.lean).
One can even restrict the test to D ≥ ε for some common ε>0 on a
compact parameter range. This last cutoff is existential. The
[compact record set](lean/NetSlowCoreBoundarySpeedFloor.lean)
containing every candidate minimal set excludes all stationary states.

On the candidate compact section, W has positive minimum. A
[regularized logarithm](lean/NetSlowCoreBoundarySafeLog.lean) gives a
global C¹ test P with dP = dW/(2W) there. Homogeneity and invariance
under adding velocity give the [identity](lean/NetSlowCoreBoundaryAreaFormula.lean)

    D σ + dP[G] = D dW[H]/(2 W).

Apply the weighted variance theorem [459](459_weighted_gap.md).
No positivity of W at a stationary point is required.

## What Euclidean area misses

For any constant c one can add c FᵀJF to the left side of the
test in 458 by adding c log(D)/2 to P on the candidate section.
See [adjusted_safe](lean/NetSlowCoreBoundarySpeedSafe.lean).
When P was zero the resulting expression is

    B_c = D vᵀJv + c FᵀJF.

For c = 1, B_c / D is the instantaneous logarithmic growth of
Euclidean area spanned by F and v. We give a globally stable example
where **every real c** has B_c strictly positive somewhere in the
interior of the prescribed class.

Set dilution zero, transfer association b = 100 and all ten other
rates one. In species order (a,z,t,p,r,c,y,h) the equilibrium is

    (1/25, 1/25, 1/50, 1/10000, 4, 1/50, 1, 1/50).

Thus E = 1401/10000, R = 126/25, R/E is about 36, and the
phosphorylated fraction is 17/84. The kinetic competition ratio is
1/2. The [parameter check](lean/NetSlowCoreBoundaryTrial.lean) and
[global stability](lean/NetSlowCoreBoundaryTrialStable.lean) use
[176](176_competition.md). The example meets its sufficient comparisons
without claiming an experimental fit.

* For c ≤ 1 put all sensor in free EnvZ and regulator in free OmpR.
  Take v proportional to (−1,−1,−1,1,−2,2,0,0).
  By [free_area](lean/NetSlowCoreBoundaryPulse.lean),
  B_c/E² = (3bR−14)/2 − 19c > 0.
* For c ≥ 1 put all regulator in free OmpR, sensor amount E/1009 in
  phosphorylated EnvZ and the rest in ATP-bound EnvZ. Take v
  proportional to (−1,0,0,0,0,0,−1,1). The [exact rates](lean/NetSlowCoreBoundaryTrialSlope.lean)
  satisfy vᵀJv = −2 and FᵀJF > 2D after unit normalization.

Both directions preserve the two totals. Interpolate each state a
short distance toward equilibrium, project its direction off the
new velocity and renormalize. Continuity preserves strict positivity
([trial_inside](lean/NetSlowCoreBoundaryInteriorTrial.lean)).

This excludes whole-class pointwise nonexpansion for this one-parameter
family. It leaves open state-dependent corrections, anisotropic area
weights, and tests on smaller invariant regions. Instantaneous expansion
is compatible with eventual convergence, even at high regulator excess
and moderate phosphorylation.
