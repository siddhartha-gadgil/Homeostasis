# 516. All supply ratios with an explicit transfer cutoff

[Theorem weighted_transfer_global](lean/NetSlowCoreBoundaryWindowLowInputWeightedGlobal.lean).
Use the notation and domains of 514. Put ρ=Q/B and H=max(1,ρ).
Only two tests remain:

    OP ≥ 1000,      1000 T η H ≤ 1.

For every positive dilution the unique positive equilibrium is globally
asymptotically stable from every nonnegative start. At zero dilution
assume R>Y, prescribe the totals and exclude the absorbing corner.
Attraction is uniform on compact subsets of admissible starts for fixed
parameters. The result includes 515 and allows arbitrary effective
phosphorylation relative to reverse exchange. Above B, increasing Q
tightens the allowable transfer rate through H, and also changes P and T.
The result does not assume a fixed protein ratio. With J in place of η
the two tests use neither total nor either protein binding rate.
The occupancy restriction OP≥1000 remains substantial. In the closed
system h*/a*=1/(OP), so it requires very low removal complex occupancy
relative to free ADP-bound EnvZ. These are sufficient model conditions
without experimental calibration.

## Why large ρ is possible

The [time identity](lean/NetSlowCoreBoundaryWindowLowInputFluxRead.lean)
ρP=1/A compensates for the large coefficient in the constrained
integrator. For f=1/O and G=1+ρ+β we have

    500 f G ≤ T+1/A+f.

In the small-reserve comparison of 513 let z maximize the load.
Then Z(z)≤17.5 TL and
(T+1/A+f)(h(u)−Z(z))≤f(y(z)−y(u)). If y(u)≥Y, the right side
is at most f G Z(z). Hence h(u)≤18 TL with no bound on ρ.
Together with the other cases of 513 this gives the
[four cumulative sensor estimates](lean/NetSlowCoreBoundaryWindowLowInputFluxShape.lean)
of 514, each at most 20 TL, now also at zero dilution on the active
core. Here L bounds the transfer flux deviation.

At [zero dilution](lean/NetSlowCoreBoundaryWindowLowInputWeightedClock.lean)
take M=max mag5 and L=ηM. Reconstruction gives
M≤(9+2G)20 TL, forcing M=0 as G≤3H.

At 0<m≤8η we have [100mTH≤1 and 10m≤A](lean/NetSlowCoreBoundaryWindowLowInputWeightedTime.lean).
The equilibrium satisfies 2H Z*≤E, which suffices for y*≤Y.
For 1000 TL H≤M the [integrator comparison](lean/NetSlowCoreBoundaryWindowLowInputWeightedRead.lean)
costs at most (1+G)20 TL≤M/10. This restores the same error bounds
as in 514. [Split the speed minimum](lean/NetSlowCoreBoundaryWindowLowInputWeightedCore.lean).
For slow catalysis take M=max|Δc| and L=JM in the signed proof.
For slow successful binding take M=max mag5, L=ηM and use the
[transfer-peak estimate](lean/NetSlowCoreBoundaryWindowLowInputFluxCross.lean)
of 513 with the improved sensor estimates.

At [m≥8η](lean/NetSlowCoreBoundaryWindowLowInputWeightedHigh.lean)
the supply bound of 515 applied to ηH gives
SηH≤QηH+mQ/500. Since Q≤HB this gives Sη≤BηH+mB/500.
Use also Sη≤mQ from 515 and 1000ηH≤O in the first test of 510.
