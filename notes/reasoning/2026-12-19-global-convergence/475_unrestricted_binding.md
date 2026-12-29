# 475. Global stability with independent binding speeds at large regulator reserve

Historical version at [7bc0c11](https://github.com/siddhartha-gadgil/Homeostasis/tree/7bc0c11e7ded370266e84870132d853793b94d19/notes/reasoning/2026-12-19-global-convergence/lean). The linked modules now prove the stronger [476](476_capture.md).

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
Take arbitrary positive kinetic constants A,B,C,D,F,b,I,J,K,N,O with

    max(A,C,F,I) ≤ q,    2C ≤ D+F ≤ 3q,    N ≤ 40q,
    B ≥ 200q,            min(J,O) ≥ 20q.

For E > 0 and R ≥ Y + 123E, the positive steady state is globally
asymptotically stable for every dilution m ≥ 0, with compact uniform
attraction at fixed parameters. All nonnegative initial states qualify
at positive dilution. At zero dilution use the prescribed totals and
exclude the absorbing corner.

Both association constants b and K are unrestricted. The threshold Y
itself depends on K. Thus at fixed totals one must still check the
reserve as K varies. Compared with [474](474_all_transfer.md) the upper
bound KE ≤ q disappears, while the sufficient reserve increases from
63E to 123E and the ADP binding condition from 20q to 200q. This
establishes robustness of convergence to variation in the two encounter
speeds within an explicit kinetic regime. The inequalities are
sufficient estimates and are not asserted to hold in vivo.

## Three simultaneous extrema

Use the coordinates of 474. Take weights (23,21,200,200,28,2)
for br* ≤ 3q/2 and (11,12,200,200,26.9,13) otherwise.
Let M > 0 be the largest weighted absolute deviation on the compact
invariant core. The reserve implies r* ≥ 120E and Ky* ≤ q/5.
The [direct tests](lean/NetSlowCoreBoundaryWindowMobileQuick.lean)
exclude Z as an active coordinate, and G and U when m ≥ q.

For m ≤ q use the strengthened [closed](lean/NetSlowCoreBoundaryWindowExcessClosed.lean)
and [growing](lean/NetSlowCoreBoundaryWindowExcessGrowing.lean) balance.
At each state, let D_l be minus the centered form with coefficient
δ replaced by l. Then D_l = G+lH minus a common correction of
[absolute size at most 27M](lean/NetSlowCoreBoundaryWindowMobileBox.lean).
For each sign maximize the [penalized observable](lean/NetSlowCoreBoundaryWindowMobileSelect.lean)
over the core and l in {0,δ,5/4},

    sign D_l − 2M |l−δ|.

Orient the deviations with the selected sign. At the maximum the
[stationary equation](lean/NetSlowCoreBoundaryWindowMobileStationary.lean) is

    0 = −a(G−V) − mG + l K x₀ (X−G−H)
        + (l−δ)(Ky* Z − (N+O+m+Ky*)H),

where 0 ≤ a ≤ q and a+δKx₀+m > 0. Comparing with the middle
observable gives δH ≤ −2δM at l=0 and H ≥ 2M at l=5/4.
At the middle one has H ≤ 2M and δH ≥ −2δM. These inequalities
give G+lH ≤ 23M, 28M and 123M at the bottom, middle and top,
respectively. At the top use H ≤ 400M and the dissipation of H
to absorb (a+m)(5/4)H. See [bottom](lean/NetSlowCoreBoundaryWindowMobileFrame.lean)
and [middle and top](lean/NetSlowCoreBoundaryWindowMobileTilt.lean).
Restoring the penalty and correction, then interpolating between
l=0 and l=5/4, gives [|G|,|U| ≤ 180M](lean/NetSlowCoreBoundaryWindowMobileControl.lean).
This excludes both coordinates. The fast transfer case now follows
from the other three direct tests.

## Slow transfer

The [complex and nucleotide estimates](lean/NetSlowCoreBoundaryWindowMobileFree.lean)
give |Δc| < 2M, |Δz| < 4M and |T| < 2M. Use Q from 474 and set

    λ = αA/(O+αA),    Q' = (1−λ)Q − λG.

Then λ ≤ 1/800 and [|Q'| ≤ 3M](lean/NetSlowCoreBoundaryWindowMobileShift.lean).
With s denoting differentiation plus dilution, the
[corrected drift](lean/NetSlowCoreBoundaryWindowMobileDrift.lean)
is sQ' = FT − (1−λ)αA Z. This cancels the H term.
If |X| reaches 21M, a joint signed peak of X+Q' and V+Q'
reaches at least 18M, so X,V ≥ 13M and Z > 0 there.
The [two derivatives](lean/NetSlowCoreBoundaryWindowMobileSlow.lean)
are strictly inward, a contradiction. Thus |X| < 21M and |V| < 23M.
No coordinate can attain the maximum.
