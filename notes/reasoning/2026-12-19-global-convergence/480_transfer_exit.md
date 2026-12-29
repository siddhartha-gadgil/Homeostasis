# 480. Both complex dissociation rates unrestricted

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
For positive rates and totals suppose

    max(A,C,F) ≤ q,   2C ≤ D+F,   min(B,J,O) ≥ 20q,
    R ≥ Y + 63E.

Then for every m ≥ 0 the positive equilibrium is globally asymptotically
stable, with uniform attraction on compact subsets of admissible starts
at fixed parameters. All nonnegative starts are admissible at positive
growth. At zero growth prescribe the totals and exclude the absorbing
corner.

The rates b,I,K,N of binding and dissociation at the two protein
complexes have no direct restrictions. Very rapid dissociation of
the phosphotransfer complex can make repeated encounters necessary
before transfer. This theorem controls eventual convergence and gives
no lower bound on the speed of adaptation. The threshold Y still
depends on K,N.

## Proof

Instead of g = br* split on gJ/(I+J) at 1.7q. Here J/(I+J)
is the fraction of chemical exits from the transfer complex that
deliver phosphate, conditional on a chemical exit before dilution.

At the [slow end](lean/NetSlowCoreBoundaryWindowMobileFree.lean)
the absolute peak of the transfer complex obeys

    (I+J)|Δc| ≤ (23.2+134/60)gM ≤ 43.5(q+Iq/J)M.

Consequently J|Δc| ≤ 43.5qM as required. At the
[fast end](lean/NetSlowCoreBoundaryWindowMobileQuick.lean)
give V weight 12−16q/J in place of 11.2. It is at least 11.2
and less than 12. The X row now has a gap of 16q against 14.8F.
In the V row the association term contributes at most
−(11.2−98.8/60)g, sufficient to dominate 16Iq/J+14.8F.
All other estimates of 479 continue to hold.
