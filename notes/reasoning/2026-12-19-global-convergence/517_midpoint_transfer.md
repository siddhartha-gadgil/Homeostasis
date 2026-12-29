# 517. Explicit slow transfer at arbitrary removal occupancy

[Theorem midpoint_global](lean/NetSlowCoreBoundaryWindowLowInputMidpointGlobal.lean).
For positive rates and totals use the notation of 516. Define

    G = 2+Q/B+β,     H = max(8,16/(OP)),    S = (2+H)η.

The following two inequalities suffice for global asymptotic stability
of the positive equilibrium across all growth rates:

    100 G (T+1/O) S ≤ 1,     16 G K P S E ≤ N+O.

At positive dilution allow every nonnegative initial state. At zero
dilution require R>Y, prescribe the totals and omit the absorbing corner.
Attraction is uniform on compact subsets of admissible starts at fixed
parameters. The tests do not use the dilution rate. One can replace
η=min(J,b(E+R)J/(I+J)) by J, making both tests independent of R and
the transfer association and dissociation rates.

The closed equilibrium ratio h*/a*=1/(OP) is unrestricted. This
complements 516, which permits arbitrary E at sufficiently slow catalysis
under a low occupancy hypothesis. Here the second condition limits the
effective flux scale ηE relative to removal binding and exit. It permits
E to increase inversely with the effective transfer speed. It is a
sufficient condition on parameters, not a measurement of cellular flux.
Unlike the qualitative cutoff of 396 it is explicit. The constants are
conservative and no calibration to living cells is claimed.

## Midpoint estimate

Take m≤Hη. Adjoin the positive equilibrium v to the compact core.
Write L=max J|Δc|, U=max|Δy| and B₀=N+O. The
[supply estimates](lean/NetSlowCoreBoundaryWindowLowInputMidpointSupply.lean)
give L≤ηE, a*≤P(η+m)E and Z*≤(T+1/O)(η+m)E.
Thus W(v)≤E+R, implying y*≤Y by the constrained integrator identity.
Also 16 G K(a*+PL)≤B₀. See the
[parameter reduction](lean/NetSlowCoreBoundaryWindowLowInputMidpointWindow.lean).

The four cumulative sensor deviations are bounded by

    d = (T+1/O)L + K(a*+PL)U/B₀.

Indeed at either signed removal complex peak, sΔa≤PL by the
[signed sensor comparisons](lean/NetSlowCoreBoundaryWindowLowInputMidpointSpan.lean).
Use Δ(ay)=yΔa+a*Δy, y≤Y+U and KYP=B₀/O in the h balance.
The remaining three signed peaks add at most TL.
See the [swing estimate](lean/NetSlowCoreBoundaryWindowLowInputMidpointSwing.lean).

If U≤8Gd then d≤2(T+1/O)L. At zero dilution reconstruction from
the constrained integrator gives this case. Otherwise take u with
sΔy(u)=U and set p=min(Y,(y(u)+y*)/2), θ=p/Y. For

    V = Δ[−θW+(1−θ)(y+(1−β)h)]

we have |V−Δy|≤Gd. At the maximum of sV both sV>0 and
sΔy>U/2. The [derivative](lean/NetSlowCoreBoundaryWindowLowInputMidpointRate.lean)
is

    V'=(1−θ)JΔc−Kβ[a(y−p)+a*(p−y*)]−mV.

Both products in brackets have sign s or vanish. Thus θ=1 is
impossible, so p is the actual midpoint. It follows that U≤2Y and
Kβ a* U≤2L. This [midpoint argument](lean/NetSlowCoreBoundaryWindowLowInputMidpointPeak.lean)
retains damping from equilibrium availability even when free
ADP-bound EnvZ becomes very scarce elsewhere on the core.
Substitution into d gives the
[sensor bound](lean/NetSlowCoreBoundaryWindowLowInputMidpointSensor.lean)
d≤5(T+1/O)L.

Apply the two signed maxima of 514 for slow catalysis or the
[transfer comparison](lean/NetSlowCoreBoundaryWindowLowInputMidpointCross.lean)
of 513 for slow successful binding. At zero dilution use the closed
reconstruction. This [collapses the core](lean/NetSlowCoreBoundaryWindowLowInputMidpointCore.lean).
For m≥Hη the [large-growth proof](lean/NetSlowCoreBoundaryWindowLowInputMidpointHigh.lean)
uses m+(F+m)C/(D+F+m)≤Q(1+mT), 16η≤mPO and the first test in 510.
