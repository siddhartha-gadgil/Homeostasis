# Global stability on the whole scarce OmpR axis

[scarce_regulator](lean/NetSlowCoreAxisRegulator.lean) completes the
regulator side of [125](125_uniform_axes.md). In the window P of
[396](396_uniform_slow.md), a single ε>0 works for all positive rates,
totals and positive growth subject to

    K R < ε (N+O).

Then R<Y and the positive equilibrium is globally asymptotically stable
from every nonnegative start, with compact-uniform attraction at each
fixed parameter choice. There is no restriction on E, R/E, the three
transfer rates or the removal dissociation rate. The conclusion R<Y
places zero growth on the boundary side of the closed classification
of [04](04_execution_trace.md). It does not give a positive steady
state at zero growth. Low regulator dosage relative to the removal
binding scale excludes sustained fluctuations even as growth slows.
This result gives no calibrated threshold for living cells.

## A bound proportional to growth on the active sensor

Write ρ=CF/[B(D+F)], τ=D/(D+F), β=O/(N+O), b₀=bJ/(I+J).
For 16R≤Y take any d>0 with

    4d≤min(Aρ,Bρ,F), d≤O, 2d≤J.

Set Z=a+z+t+h and introduce the [linear readings](lean/NetSlowCoreAxisDrainForm.lean)

    V=(1+ρ/2)a+z+(1+3τ)t/4+(1+ρ/2+4β)h,
    W₁=V+(2−J/[2(I+J)])c+2r.

Along complete trajectories with prescribed totals, [differentiation](lean/NetSlowCoreAxisDrainDrift.lean)
and y≤R give

    V' + d Z + 2Oh ≤ mE+Jc,
    W₁' + d(Z+c) + b₀pr/2 ≤ m(E+2R).

In particular 4Kβy≤Aρ/4. The second reading counts free OmpR
and the transfer complex so that their binding and catalytic terms
both contribute dissipation. For C₀=6+ρ we have
[a≤V≤C₀ Z and V+2r≤W₁≤C₀(Z+c)+2r](lean/NetSlowCoreAxisDrainBounds.lean).

Put H=m(E+2R)/d. We claim [a≤C₀(C₀+9)H](lean/NetSlowCoreAxisDrainCap.lean)
throughout any compact invariant core. If E≤2H this follows at once.
Otherwise at the [maximum of W₁](lean/NetSlowCoreAxisDrainPeak.lean),
Z+c≤H, so p≥E/2 and b₀E r₀≤4dH with r₀ the free regulator
there. Everywhere a+2r≤C₀H+2r₀. For b₀E≥d this gives
a≤(C₀+8)H. For b₀E≤d it gives b₀E r≤(C₀+8)dH.
At the [maximum of c](lean/NetSlowCoreAxisDrainFlux.lean) this bounds
Jc by the same quantity. At the maximum of V we now obtain
Z≤(C₀+9)H, proving the claim.

## Closing the estimate for arbitrarily small dilution

Use G=centerGain from [400](400_center.md). Since y*≤Y/16,
the [explicit test](lean/NetSlowCoreAxisDrainGlobal.lean)

    2G C₀(C₀+9)(E+2R)<d

suffices. The factor m in H cancels the m in the centered comparison.
To obtain uniformity, [396](396_uniform_slow.md) handles J below a
fixed positive cutoff. For the remaining J, [drain_window](lean/NetSlowCoreAxisDrainWindow.lean)
gives a common positive d and C₀≤6+P³. Since G(N+O)/K and
(N+O)/(KY) are bounded in terms of P, [drain_uniform](lean/NetSlowCoreAxisDrainUniform.lean)
proves global stability when K(E+2R)/(N+O) is sufficiently small.

Finally [397](397_regulator_axis.md) covers R≤δE with KR/(N+O)
small. Otherwise E+2R≤(2+1/δ)R, so the new estimate applies.
Only the scarce EnvZ side remains for the general minimum in 125.
