# 184. Global asymptotic stability throughout the critical band

For every fixed positive kinetic vector and positive EnvZ total E, there is a
δ>0 such that 0<m<δ and |R−s|<δ imply global asymptotic stability of the
positive steady state. All nonnegative initial data are allowed, even off
the target totals. At m=0 the same holds for s<R<s+δ on the prescribed
class minus the fully phosphorylated corner. Attraction is uniform over
compact admissible sets for each fixed parameter choice.

The result covers the full square-root crossover as dilution tends to zero.
In this regime the stationary output prediction describes the long-time
readout independently of the preparation. Neither the width of this band
nor the position of any experimental condition inside it has been estimated.

## Proof in Lean

1. [EnvZCriticalCone](../../../LeanTheory/Design/EnvZCriticalCone.lean).
   The exact secant at the corner is a positive linear system on the six
   active coordinates with left weight W and positive right null vector v.
   The weighted quadratic energy derivative is minus a sum of ten squares
   with positive coefficients. Equality forces all six ratios d_i/v_i to
   agree. On the unit sphere in the conserved difference space consider
   B(d,d) = W(v) W(d²/v) − (1+η) W(d)². For small η>0 the nonpositive
   cone gives strict ordering of a with W and reverse ordering of y.
   The tube lemma also gives strict decrease outside the cone for nearby
   secants. Dilution contributes −2mB. Maximizing B over pairs on a compact
   invariant set proves alignment for every pair.
2. [EnvZCriticalLimit](../../../LeanTheory/Design/EnvZCriticalLimit.lean).
   The uniform drift from 182 at a maximum traps every complete compact
   invariant set near the corner. The minimum and maximum of W both have
   zero drift. At the minimum y≤s. Moving to a distinct maximum strictly
   increases a and decreases y, contradicting the drift balance. At zero
   dilution the argument requires exclusion of W=0.
3. [EnvZCriticalGlobal](../../../LeanTheory/Design/EnvZCriticalGlobal.lean).
   The closed barrier W(t)≥min(R−s,W(0)) excludes the corner. Compact
   joint limit sets and their unions now give one equilibrium, positivity,
   convergence and uniform attraction. Finite-time continuous dependence
   gives stability. The main statement is Critical.critical_global.

No comparison between the kinetic rates is required. The theorem does not
address arbitrary dilution or totals outside the stated band.
