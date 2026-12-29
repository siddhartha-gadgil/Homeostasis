# 477. Global stability throughout the donor reserve regime for arbitrary binding speeds

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
Take positive rates A,B,C,D,F,b,I,J,K,N,O satisfying

    max(A,C,F,I) ≤ q,    2C ≤ D+F ≤ 3q,    N ≤ 40q,
    min(B,J,O) ≥ 20q.

If E > 0 and R ≥ Y + 63E, the positive steady state is globally
asymptotically stable for every dilution m ≥ 0, with compact uniform
attraction at fixed parameters. At positive dilution all nonnegative
starts qualify. At zero dilution prescribe the totals and exclude
the absorbing corner.

This removes KE ≤ q from 474 without strengthening any other
hypothesis. There is no direct condition on either association rate.
The reserve is relative to Y, which depends on K. The result separates
the two encounter speeds from first-order kinetics in a regulator-rich
regime. The reserve is a sufficient bound in the model and is not a
claim about measured protein abundance or a guarantee of fast response.

## Proof changes from 475 and 476

Use the [weights](lean/NetSlowCoreBoundaryWindowMobilePeak.lean)
(23.2,21,110,110,35,6) when br* ≤ 1.7q and
(11.2,12,110,110,32,14.8) otherwise. Again |H| ≤ 131M
by the removal equation. The [direct tests](lean/NetSlowCoreBoundaryWindowMobileQuick.lean)
exclude Z in both cases, G and U for m ≥ q/5, and all remaining
coordinates in the faster case once G,U have been excluded.

For m ≤ q/5 take tilts 0,δ,1.14 and the penalty of 475.
The [stationary estimates](lean/NetSlowCoreBoundaryWindowMobileTilt.lean)
are now 24M, 29M and 42M. At the top, use
(1.14−δ)16.5q ≥ 1.485q > 1.14(q+q/5)
and 21+0.14(131) < 42. The common correction costs at most
31M, so the score is at most 73M and [|G|,|U| ≤ 107M](lean/NetSlowCoreBoundaryWindowMobileControl.lean).

For slower transfer, the [complex and nucleotide bounds](lean/NetSlowCoreBoundaryWindowMobileFree.lean)
give J|Δc| ≤ 43.5qM, |Δc| < 2.2M, |Δz| < 11.4M and |T| < 6M.
Keep the corrected rows of 475. Set t = (1−λ)(1−τ) in [0,1].
Then Q' = (1−λ)αZ − tT − λG and
[|Q'| ≤ (1.05+6t)M](lean/NetSlowCoreBoundaryWindowMobileShift.lean).
If |X| reaches 21M, at a joint oriented peak the larger corrected
row reaches (19.95−6t)M. Both V and X are at least 4M.
If Z ≤ 0 there, use X = Z+Δz+T to obtain

    (19.95−6t−2.2)M ≤ X+Q' ≤ (11.4+6(1−t)+110/800)M.

This is impossible. Keeping the common coefficient of T in both
estimates removes the extra ADP capture condition. Now Z > 0
and both corrected rows have strictly inward derivatives at a
maximum, giving the [contradiction](lean/NetSlowCoreBoundaryWindowMobileSlow.lean).
