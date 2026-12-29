# 519. A single transfer test below equal removal occupancy

[Theorem range_global](lean/NetSlowCoreBoundaryWindowLowInputRangeGlobal.lean).
For positive rates and totals write G=2+Q/B+β, f=1/O. Assume

    f + 1000 G (T+f) P η ≤ P.

For each positive dilution the positive equilibrium is globally
asymptotically stable from every nonnegative start. At zero dilution
assume R>Y, prescribe both totals and exclude the absorbing corner.
Attraction is uniform on compact subsets at fixed parameters.

Equivalently the closed ratio h*/a*=f/P plus 1000 G (T+f) η is at
most one. Every ratio strictly below one permits some positive transfer
cutoff. Using J instead of η yields a test independent of protein
abundances and both binding rates. This complements 516, whose speed
bound can be better at very low occupancy. The equal-occupancy line is
a limit of the estimate. No instability is inferred there. The slow
transfer assumption has no joint experimental verification for native
EnvZ–OmpR. Groban et al. reported rapid in vitro phosphotransfer.

## Opposite output extrema

Put H=P/(P−f). For m≥8Hη use the growth estimate of 517.
Otherwise take L=max J|Δc| on a compact core with equilibrium adjoined.
The [supply comparison](lean/NetSlowCoreBoundaryWindowLowInputRangeSupply.lean)
gives P(Jc*+mE)≤5a*/4. For a*≤8HPL the total feed on the core
is therefore at most 11HL. At a maximum z of the sensor load,
[Z(z)≤11(T+f)HL](lean/NetSlowCoreBoundaryWindowLowInputRangeLoad.lean).
As f(1+Q/B+β)≤T+1/A+f, the argument of 516 bounds the
[positive h peak](lean/NetSlowCoreBoundaryWindowLowInputRangeSmall.lean)
when its free output exceeds Y. Below Y use the h equation directly.

For a*≥8HPL scale the minimum, equilibrium and maximum free outputs by
K/(N+O+m) to obtain l,q,r. Then Hq+1≤H. Set a=a*, b=PL, e=fL,
i=max Δh and j=max(−Δh). The [four extrema](lean/NetSlowCoreBoundaryWindowLowInputRangeLarge.lean)
give

    i ≤ (a+b)r−aq,          j ≤ aq−(a−b)l,
    aq ≤ (a+i+b+e)l+e,      (a−j−b−e)r ≤ aq+e.

Combining the last two inequalities uses il+jr. Substitution cancels
the two terms involving alr, giving

    a(r−l) ≤ qa(r−l)+4b(r−l)+8b.

Thus [a(r−l)≤16Hb and i,j≤19Hb](lean/NetSlowCoreBoundaryWindowLowInputRangeGap.lean).
In both cases all four cumulative deviations are bounded by
[25H(T+f)L](lean/NetSlowCoreBoundaryWindowLowInputRangeSensor.lean).
The [generalized core argument](lean/NetSlowCoreBoundaryWindowLowInputMidpointCore.lean)
then applies with effective time 5H(T+f).
