# 505. Arbitrarily fast removal binding with slow transfer and scarce EnvZ

**Theorem** ([rare_supply](lean/NetSlowCoreBoundaryWindowLowInputMixed.lean)).
For every 0 < r ≤ 1 ≤ T there is q > 0 such that all positive
rates and totals satisfying

    A/J, B/J, N/J, O/J in [r,T],    I/J ≤ T,
    E/R ≤ T,     Y/R ≤ 1−r,
    Q/J ≤ q,     min(Q/(bR), E/R) ≤ q

give global asymptotic stability of the positive equilibrium at
every dilution m ≥ 0. Include all nonnegative starts when m > 0.
At m = 0 use the stated totals and exclude the absorbing corner.
At fixed parameters attraction is uniform on compact sets of
admissible initial states.

In particular the rare-sensor case permits every positive transfer
association rate b and every positive removal association rate K
consistent with the output ceiling. Even if the transfer step is
slow compared with supply there is no lower cutoff on the target.
The KE/J restriction of [504](504_dual_peaks.md) has disappeared.
The earlier proof is recorded at d9e575d. No rate of relaxation,
numerical value for q or joint physiological calibration is claimed.

## Proof

In the notation of 504 use the [corrected donor stock](lean/NetSlowCoreBoundaryWindowLowInputDrive.lean)

    Z = X + γt − (G/A)(a+h) + (G/O)(r−p).

Here r inside the dynamics denotes free OmpR. The identity
(r−p)' = Oh−Ft+m(R−r+p) gives

    Z' = G(E−p−c) − (G/O)(Ft−mR) − jbpr − mZ.

This cancels the removal complex h. Its deviation could be large
at fast removal binding. The new forcing is controlled since
F|Δt| ≤ QM, while G/O ≤ Q/O. The [forward](lean/NetSlowCoreBoundaryWindowLowInputForward.lean)
and [reverse](lean/NetSlowCoreBoundaryWindowLowInputReverse.lean)
comparison errors become 5ηM and 7ηM. Use 20η < δσ in the
[separation estimate](lean/NetSlowCoreBoundaryWindowLowInputSeparation.lean).

Once donor deviations are small, the [closing argument](lean/NetSlowCoreBoundaryWindowLowInputComparison.lean)
first bounds (1−τ)|Δt|. Either F/(D+F) is small or low supply
forces C small and the offset estimate applies. Now the removal
estimate of [501](501_unbounded_removal.md) bounds h independently
of K. The remaining sensor and regulator estimates give rigidity.
