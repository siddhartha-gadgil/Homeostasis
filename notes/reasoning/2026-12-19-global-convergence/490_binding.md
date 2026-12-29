# 490. Linear inverse-excess binding requirement at low ATP occupancy

**Theorem** ([weak_capture_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
For positive rates and totals and 0 < ε ≤ 1 assume

    B ≥ 20 max(A,F),   2C ≤ ε²(D+F),   min(J,O) ≥ 20F,
    R ≥ (1+ε/9)Y + εE/2 + 4F/b_eff,   b_eff = bJ/(I+J).

For all m ≥ 0 the positive equilibrium is globally asymptotically stable
with compact uniform attraction at fixed parameters. All nonnegative
starts qualify at positive dilution. At zero dilution fix the totals
and exclude the absorbing corner.

**Corollary** ([weak_excess_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)).
For δ > 0 with R ≥ Y+δ let L = max(δ,2Y/9+E). Under the same ADP
and catalytic bounds it suffices that

    2CL² ≤ δ²(D+F),   δ b_eff ≥ 8F.

Take ε = δ/L. The required binding speed now grows linearly in
inverse excess. The quadratic dependence remains in the ATP capture
condition, which also affects Y. Neither scaling is claimed necessary.

## Joint proof with 488

In [occupancy_global](lean/NetSlowCoreBoundaryWindowMobileTrade.lean)
allow 1 ≤ ξ ≤ 1/ε. Replace the transfer contribution by 4ξF/b_eff.
In the general theorem of 489 impose θ ≤ εξ and 40αA ≤ ε²ξF,
keeping the other assumptions. For 488 take ξ = 1/ε and θ = 1.
For slow ATP capture take ξ = 1 and θ = ε.

The [weighted pool derivative](lean/NetSlowCoreBoundaryWindowMobileCharge.lean)
at a high peak now gives

    Ft + 0.85Jc + ε b_eff pr/10 ≤ ε²ξFa/20.

Since εξ ≤ 1, the earlier downstream estimate still applies. Thus
b_eff r ≥ 4ξF at the peak and 8p ≤ εE. Use Q' = ξF(1+I/J) in
the two free regulator floors and X = εbE as before. The donor
pool term θF(1+I/J)bE is at most Q'X by θ ≤ εξ. The scalar
comparison then closes because ξ ≥ 1.
