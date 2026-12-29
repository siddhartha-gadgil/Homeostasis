# 494. Prescribed output with slow or fast transfer and weaker ADP capture

**Theorem** ([exchange_target](lean/NetSlowCoreBoundaryWindowMobileFamily.lean)).
Assume positive rates and totals, 0 < δ < R, B ≥ 20A, min(J,O) ≥ 20F.
Write b_eff = bJ/(I+J). Assume at least one of

    B ≥ 20F,   126A+30 b_eff R ≤ 9.2B,   δ b_eff ≥ 8F.

Use L = max(δ,7E,2R/9+E). For every ATP capture rate

    0 < C ≤ min(δ²(D+F) min(1, δ b_eff/(8F)) / (3L²), δB(D+F)/(40FL))

and every 0 < y ≤ R−δ, setting K = ACF(N+O)/(B(D+F)Oy)
gives undiluted set point y and global asymptotic stability at each
dilution m ≥ 0. Attraction is uniform on compact sets of admissible
starts at fixed parameters. All nonnegative starts qualify at positive
growth. At zero growth prescribe totals and exclude the absorbing corner.
For any K with Y+δ ≤ R the same stability conclusion holds by
[below_capture_limit](lean/NetSlowCoreBoundaryWindowMobileFamily.lean).

When B is small relative to F, sufficiently slow and sufficiently fast
effective transfer are both covered. The region between these tests
remains undecided by this theorem. No bifurcation or measured rates
are implied. Under B ≥ 20F the original cutoff of 492 still applies.

## Slow transfer estimate

The fast alternative follows from 493. For the slow case use
[joint_load](lean/NetSlowCoreBoundaryWindowMobileTrade.lean).
The tight donor estimate from 491 gives 26p ≤ r* at every point
of the invariant core. In the slow transfer comparison the deviation
bounds for p,r are 23.9M and 134M. Thus at a peak of the absolute
complex deviation,

    (I+J)|Δc| ≤ (23.9+134/26)br*M < 30bRM.

Consequently J|Δc| < (9.2B−126A)M under the second exchange test.
The first test yields the same bound through J|Δc| ≤ 57.995FM.
Either suffices for the [nucleotide estimate](lean/NetSlowCoreBoundaryWindowMobileFree.lean)
B|Δz| ≤ 126AM + J sup|Δc| < 9.2BM.
