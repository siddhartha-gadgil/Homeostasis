# Absorbing the mixed binding term at large sensor supply

The product-extremum estimate of [378](378_product_peak.md) depends on
the absolute ADP exchange speeds. To handle arbitrarily fast exchange,
[damped_row](lean/NetSlowCoreDampedRow.lean) controls the mixed term
directly in a derivative estimate.

Let M>0 be the maximum five-coordinate magnitude of [379](379_clipped_energy.md).
Use x,Y,H for deviations in ADP-bound sensor, free output and removal
complex divided by M, and j for the transfer flux deviation divided by M.
Write a for actual ADP-bound sensor and p=min(2,a*/M).
Set B₀=N+O and let K denote removal binding. For d>0 with
d²Ka*≥3B₀, the output row gives

    B₀(x+p)Y + d Y Y'
      ≤ 3B₀d/2 + dY(j+NH−Ky*x) − dKaY²/2.

Indeed 0≤x+p≤3 and a*(x+p)≤3a, even when the coefficient is
clipped. Multiply the latter comparison by d²K. Young's inequality
then absorbs the mixed term in half the binding loss. See
[clipped_sensor and damped_product](lean/NetSlowCoreDampedProduct.lean).
The estimate needs no upper bound on A,B,C,D or on dissociation N.

## Remaining argument

For the large-pool case try the energy

    S/(ACF) + pU/O + dY²/(2B₀)

in normalized deviations, with S as in [373](373_storage.md) and
U=H+Y. The mixed term −(x+p)H equals −(x+p)U+(x+p)Y.
The proved row estimate bounds the last term together with the
derivative of the added square. The intended next steps are a uniform
lower bound on U approaching zero from below and a coercivity argument
at the energy maximum. The last square in S/(ACF) controls the mobile
deviation even if the first two coefficients vanish. Use the sensor
bounds of [381](381_pool_growth.md) to reconstruct the remaining
coordinates from mobile and pooled output. These steps are still open.
