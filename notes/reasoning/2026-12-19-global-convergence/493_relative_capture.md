# 493. Replace the ADP capture floor relative to phosphorylation

**Theorem** ([relative_capture_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
For positive rates and totals and 0 < ε ≤ 1 assume

    B ≥ 20A,   40FC ≤ εB(D+F),   2C ≤ ε²(D+F),   min(J,O) ≥ 20F,
    R ≥ (1+ε/9)Y + εE/2 + 4F/b_eff.

Then at every dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable with uniform attraction on compact sets of
admissible starts at fixed parameters. All nonnegative starts qualify
at positive growth. At zero growth prescribe the totals and exclude
the absorbing corner.

This extends 490. The previous B ≥ 20F was sufficient since
2C ≤ ε²(D+F) and ε ≤ 1. Here B/F can be small if ATP capture is
slow and the comparison with ADP release holds. The effective
transfer requirement remains. The rate comparisons are sufficient
model hypotheses and are not inferred from experimental data.

## Proof

The relevant ratio is α = CF/(B(D+F)). The new hypothesis gives
α ≤ ε/40. At equilibrium the ATP balance implies 40Ft ≤ Bz.
For A ≤ F combine this with Bz = Aa + m(a+h) and mh ≤ Ft to
obtain 39Ft ≤ (F+m)a. When A ≥ F use 40At ≤ Bz instead and
multiply the resulting bound by F/A. See [MobileRates.flux](lean/NetSlowCoreBoundaryWindowMobileBox.lean).

The [closed](lean/NetSlowCoreBoundaryWindowExcessClosed.lean)
and [growing](lean/NetSlowCoreBoundaryWindowExcessGrowing.lean)
balance arguments only need the corresponding ratio bound since
CF/(B(D+F+m)) ≤ α. In the fast transfer argument B ≥ 20A controls
the nucleotide comparison. The previous separate bound on B/F is
retained as a conditional hypothesis only in the slow transfer case,
excluded here by the equilibrium free regulator floor.
