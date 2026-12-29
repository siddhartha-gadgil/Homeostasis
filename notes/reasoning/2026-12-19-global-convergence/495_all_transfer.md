# 495. Arbitrary transfer at low ATP capture

**Theorem** ([any_target and all_transfer](lean/NetSlowCoreBoundaryWindowMobileFamily.lean)).
Assume positive rates and totals and

    B ≥ 20A,   min(J,O) ≥ 20F.

Given 0 < δ < R define

    L = max(δ,7E,2R/9+E,24bδE/B),
    C₀ = min(δ²(D+F) min(1,δ b_eff/(8F)) / (3L²), δB(D+F)/(40FL)),
    b_eff = bJ/(I+J).

For every 0 < C ≤ C₀ and every target 0 < y ≤ R−δ choose
K = ACF(N+O)/(B(D+F)Oy). The undiluted set point equals y.
For each dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable with compact uniform attraction at fixed
parameters. At positive growth allow all nonnegative starts. At zero
growth prescribe the totals and exclude the absorbing corner.
The same stability conclusion holds for any K with Y+δ ≤ R.

**Corollary** ([small_capture_relative](lean/NetSlowCoreBoundaryWindowMobileFamily.lean)).
With every other rate held fixed, all sufficiently small positive ATP
capture rates give global stability at every dilution. Take δ = R/2
and further bound C by R C_old/(2Y_old).

Thus neither theorem needs a minimum B/F ratio or a separate restriction
on effective transfer. The cutoff depends on the transfer kinetics and
can be very small. The earlier tests of 492 and 494 retain their
sharper cutoffs when applicable. The family prescribes the undiluted
output only. No uniform rate of convergence or experimental control
of the kinetic parameters is claimed.

## Cancelling dissociation and ATP occupancy

Write P,T,Z,Hc for the absolute maxima of deviations in p,t,z,c
on the invariant core. Put ε = δ/L. The weighted pool bounds give
p ≤ 0.235εE, hence 100bp ≤ B. In the slow comparison |Δr| ≤ 134M,
so b p |Δr| ≤ 1.34 BM. At the c and p peaks,

    (I+J)Hc ≤ br*P + 1.34 BM,
    br*P ≤ FT + I Hc + 1.34 BM.

Consequently J Hc ≤ FT + 2.68 BM. At the z and t peaks,

    (B+C)Z ≤ 126AM + DT + J Hc,
    (D+F)T ≤ CZ.

Combining gives BZ ≤ (126A + 2.68B)M < 9.2 BM. See
[cancellation and nucleotide](lean/NetSlowCoreBoundaryWindowMobileFree.lean).
This supplies the missing estimate in 494 regardless of b_eff R.
The same slow and fast donor comparisons now apply for every b.
