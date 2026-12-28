# 466. A finite maximum of transverse area measurements

At a transfer binding event the Jacobian contains two terms, proportional
to free regulator and to phosphorylated sensor. The [previous metric](465_wide.md)
could absorb an arbitrarily large coefficient on the first. We introduce
a sufficient test that can absorb both by changing the active measurement
of area. The analogous test on removal binding gives a condition involving
only first-order kinetics.

## The maximum theorem

Take a nonempty finite family of nonnegative C¹ functions Wᵢ(x,v)
satisfying the homogeneity and shift identities of [460](460_area_test.md).
On the total class at every moving x take v tangent to both totals,
of unit Euclidean length and orthogonal to the velocity F. Suppose

    max Wᵢ > 0,
    dWᵢ[(F,Jv)] < 0 whenever Wᵢ = max Wⱼ.

Then [global asymptotic stability follows](lean/NetSlowCoreBoundaryEnvelopeSafe.lean)
under the usual admissibility conventions. It suffices to check on
candidate minimal invariant sets on the basin boundary. Individual
measurements can vanish. At ties all active measurements must decrease.

For the proof suppose convergence fails. On the compact transverse
bundle given by [duality](lean/NetSlowCoreBoundaryDual.lean), put
Dᵢ = dWᵢ[(F,Jv)]. For some natural n one has everywhere

    Σ Wᵢⁿ Dᵢ < 0.

Indeed, otherwise take witnesses for increasing n and pass to a
convergent subsequence. At the limit choose a maximizing index i.
Divide by the positive Wᵢⁿ along the tail. A strictly smaller limiting
measurement makes a [vanishing contribution](lean/NetSlowCoreBoundaryEnvelopeRatio.lean).
All limiting maximizers have eventually negative derivatives, and
the contribution of i stays strictly below zero. This proves the
[compact power estimate](lean/NetSlowCoreBoundaryEnvelopePower.lean).

Use P = log(Σ Wᵢⁿ⁺¹)/(2(n+1)) with the logarithm smoothly continued
below a positive floor. The [sum rule](lean/NetSlowCoreBoundaryEnvelopeSum.lean)
and [logarithmic derivative](lean/NetSlowCoreBoundaryEnvelopeLog.lean)
give the dual defect as

    |F|² Σ Wᵢⁿ Dᵢ / (2 Σ Wᵢⁿ⁺¹) < 0,

contradicting duality. This argument never differentiates the maximum.

## Removing binding coefficients from the test

Use functions Qᵢ(f,v) and take Wᵢ(x,v) = Qᵢ(F(x),v). Require the
[weight identities](lean/NetSlowCoreBoundaryEnvelopePull.lean), including
joint homogeneity of degree four. Test independent pairs f,v preserving
both totals. The derivative now applies J to both entries.

For a substrate coordinate j and binding reaction vector d let
T(w) = w + wⱼ d. Apply T simultaneously to both entries. Require
the maximum to be nonincreasing under this map for every pair and
each Qᵢ convex along the line joining the pair to its image. The
[one-sided derivative](lean/NetSlowCoreBoundaryEnvelopeReset.lean)
of every active measurement along this binding contribution is then
nonpositive. These are auxiliary linear maps on variations. No change
to the chemical dynamics is made.

For transfer the coordinates are p and r, and d consumes one of each
and creates a transfer complex. The [Jacobian split](lean/NetSlowCoreBoundaryEnvelopeSplit.lean)
now removes both transfer contributions regardless of b. Dilution
contributes −4m Qᵢ. For the remaining matrix test positivity of the
maximum and strict decrease of each active measurement at the four
corners of

    0 ≤ Ka ≤ KE,    0 ≤ Ky ≤ K H,

where H is the [recurrent output ceiling](463_strip.md). Affinity
gives [global stability](lean/NetSlowCoreBoundaryEnvelopeGlobal.lean).
Here K denotes removal association. If the same map tests also hold
for removal, with coordinates a and y and the removal reaction vector,
it suffices to check strict decrease for the first-order part alone.
This [last criterion](lean/NetSlowCoreBoundaryEnvelopeAll.lean)
then covers every positive pair of association rates and totals and
every nonnegative dilution. At zero growth require R above the set
point, prescribed totals and exclusion of the absorbing corner.

These are conditional criteria. Existence of the required weights for
general first-order rates remains open.
