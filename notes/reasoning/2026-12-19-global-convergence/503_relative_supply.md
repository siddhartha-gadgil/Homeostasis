# 503. A dimensionless low-supply theorem down to vanishing sensor abundance

**Theorem** ([relative_supply](lean/NetSlowCoreBoundaryWindowLowInputRelative.lean)).
For 0 < r ≤ 1 ≤ T there exists q > 0 such that all positive
rates and totals satisfying

    E/R ≤ T,    Y/R ≤ 1−r,
    A/J, B/J, N/J, O/J in [r,T],    I/J ≤ T,
    Q/J ≤ q,    Q/(bR) ≤ q

give global asymptotic stability of the positive equilibrium at
every m ≥ 0. At positive dilution every nonnegative start qualifies.
At zero dilution use the prescribed totals and exclude the absorbing
corner. The attraction is uniform on compact sets of admissible
starts for each fixed parameter choice.

Here Q = CF/(D+F) is effective phosphate supply per unit free
sensor at zero-growth equilibrium, J the catalytic transfer rate,
and bR the pseudo-first-order transfer association rate if all OmpR
is free and unphosphorylated. The conditions compare supply with
both association and catalytic transfer. They allow arbitrarily low
positive sensor-to-regulator ratios. Thus one cutoff covers a rare
sensor together with slow or fast transfer association and arbitrary
ATP occupancy, subject to the displayed inequalities. The theorem
does not locate experimental parameters relative to q, guarantee a
uniform convergence rate, or include the zero sensor limit.

## Proof

1. On a compact invariant core the [stock minimum](lean/NetSlowCoreBoundaryWindowLowInputSensor.lean)
   satisfies W ≥ R−Y. Indeed W ≥ R−y pointwise. At a lower minimum
   the drift would be positive since y > Y and either m > 0 or the
   ADP-bound sensor is positive. The same proof works at equilibrium.
   Since Q/B ≤ 1 in the proof, W is at most free unphosphorylated
   OmpR plus 3E. This yields a reserve of R−Y−3E.
2. For sufficiently [scarce sensor](lean/NetSlowCoreBoundaryWindowLowInputScarce.lean)
   this reserve controls the transfer flux at a maximum of EnvZ-P.
   In the estimates of 502 one can now use the fixed lower bound on
   R−Y in place of a lower bound on E. For larger E apply 502 with
   a reduced lower bound. Taking the smaller of the two cutoffs gives
   [sensor_uniform](lean/NetSlowCoreBoundaryWindowLowInputAbundance.lean).
3. The [change of units](lean/NetSlowCoreBoundaryWindowLowInputUnits.lean)
   x(t) ↦ a x(dt) multiplies totals by a, first-order rates and
   dilution by d, and both bimolecular rates by d/a. The
   [transport theorem](lean/NetSlowCoreBoundaryWindowLowInputRescale.lean)
   preserves the complete stability assertion, including compact-set
   attraction and stability relative to fixed totals at m = 0.
   Set a = 1/R and d = 1/J.
