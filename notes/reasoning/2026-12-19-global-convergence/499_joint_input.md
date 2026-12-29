# 499. Effective phosphate supply alone suffices at prescribed output

**Theorem** ([prescribed_supply](lean/NetSlowCoreBoundaryWindowLowInputSupply.lean)).
Fix positive E,R, the seven positive rates other than C,D,F,K, and
a closed interval [y₀,y₁] inside (0,R). There is q > 0 such that
for all positive ATP capture C, dissociation D and phosphorylation F
with Q = CF/(D+F) ≤ q, and all targets y in that interval, setting

    K = A Q (N+O)/(B O y)

gives undiluted set point y and global asymptotic stability of the
positive equilibrium for every dilution m ≥ 0. At m > 0 every
nonnegative start qualifies. At m = 0 the totals must agree and
the absorbing corner is excluded. The equilibrium output may shift
under growth. The theorem gives no uniform relaxation time.

**More generally** ([weak_removal](lean/NetSlowCoreBoundaryWindowLowInputSupply.lean)),
for any fixed ceiling Ymax < R, there are L,q > 0 such that
K ≤ L, Q ≤ q and Y ≤ Ymax suffice. The additional ratio condition
of 498 disappears. This covers simultaneous slowing of all three
ATP steps in fixed proportions, which need not reduce the fraction
of sensor bound to ATP. Matching the removal association rate to Q
keeps a nonzero undiluted target. The result is a kinetic prediction
without an assertion about measured rate ranges.

## Proof

The new [joint cutoff](lean/NetSlowCoreBoundaryWindowLowInputConditions.lean)
requires only small C and K under the same output ceiling. To combine
it with 498, let ρ be the ratio cutoff there. Whenever min(C,F)/(D+F)
exceeds ρ, Q exceeds Cρ, so small Q forces small C. For prescribed
targets bounded away from zero, K is uniformly bounded by a constant
times Q.

The difficulty is controlling ATP-bound sensor t when D+F can be
arbitrarily small. On a compact invariant core take ε ≤ 1 positive
with (1+ε/9)Ymax + εE ≤ R. The [modified balance](lean/NetSlowCoreBoundaryWindowLowInputJoint.lean)
subtracts ε/100 times Mobile.carry k 1 from W. At its minimum w
the [derivative bounds](lean/NetSlowCoreBoundaryWindowLowInputPayment.lean)
and [comparison](lean/NetSlowCoreBoundaryWindowLowInputFloor.lean) give

    0.7 εE + p(u) ≤ r(u) + (1−τ)(t(w)−t(u)).

Here p is phosphorylated sensor and r free unphosphorylated regulator.
Control the [excursion](lean/NetSlowCoreBoundaryWindowLowInputExcursion.lean)
using extrema of t−l(a+h) with l=C/(A+B+m). At either extremum

    [l(A+m)+D+F+m]t = l(A+m)(E−p−c)−lAh.

Thus the excursion costs at most max(p+c) plus a small error.
At the weighted donor peak z, max(p+c) is close to p(z), so this
term cancels against the left side. The resulting [reserve](lean/NetSlowCoreBoundaryWindowLowInputReserve.lean)
r(z) ≥ εE/2 suffices to bound the donor pool. Finally separate the
donor and ATP deviation scales in the [rigidity proof](lean/NetSlowCoreBoundaryWindowLowInputRigid.lean).
Small K controls deviations of the removal complex directly, allowing
the coupled sensor equations to control ATP deviations even at high occupancy.
