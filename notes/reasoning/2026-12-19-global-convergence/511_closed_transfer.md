# 511. Explicit transfer cutoff at zero dilution

[Theorem rest_global](lean/NetSlowCoreBoundaryWindowLowInputRestGlobal.lean).
For positive rates and totals let

    Q = CF/(D+F),    P = B/(AQ),    T = P+1/Q+1/F,
    η = min(J,b(E+R)J/(I+J)).

At m=0 and R>Y the positive equilibrium is globally asymptotically
stable on the prescribed class excluding the absorbing corner if

    Q ≤ 10B,    OP ≥ 1000,    1000 T η ≤ 1.

At fixed parameters attraction is uniform on compact subsets of this
domain. The time P is the equilibrium amount of ADP-bound sensor per
unit delivered flux. T is the corresponding value for the three
uncomplexed nucleotide states together. Indeed with j*=Jc*,
a*=Pj*, z*=j*/Q, t*=j*/F and h*=j*/O. Thus the second condition
limits removal complex occupancy relative to ADP-bound sensor.
The third compares effective transfer with the sensor cycle.
Using J for η makes the test independent of both binding rates,
both complex dissociation rates and protein totals, apart from
equilibrium existence. These sufficient constants are conservative.

Unlike the qualitative cutoff in 389, the bound allows C or F to
vanish along a family if transfer slows accordingly. There is no
fixed window for C/D, A/B or F/O. Conversely 389 does not require
the two new restrictions on Q/B and OP. The growth test in 510
does not interpolate this result to all intermediate dilutions.

## Argument

Take M=max(|Δa|+|Δz|+|Δt|+|Δh|+|Δy|) on a compact invariant
core and adjoin the equilibrium. Then |Δj|≤L=ηM. For either sign s,
let H=max sΔh. The [signed peaks](lean/NetSlowCoreBoundaryWindowLowInputRest.lean)
of x=a+h, V=x+z, Z=V+t satisfy

    X≤H+PL,    V_peak≤X+L/Q,    Z_peak≤V_peak+L/F.

In particular sΔa≤PL at the signed h peak. Write D₀=PL and
W=max|Δy|. The [equilibrium identities](lean/NetSlowCoreBoundaryWindowLowInputRestGain.lean)
give 1000Ky*≤N+O and 1000h*≤a*.

If a*≥8D₀, the h equation at that peak gives
(N+O)H≤Ky*D₀+2Ka*W. Now choose s opposite the sign at an
absolute y peak. At this point sΔh≥−L/O by maximizing
−sΔ(y+h) separately. The [y equation](lean/NetSlowCoreBoundaryWindowLowInputRestOutput.lean)
then gives

    −(N+O)L/O ≤ K sΔ(ay) ≤ Ky*(H+2D₀)−Ka*W/2.

For s=−1 use H≤h* to get a≥a*/2. For s=1 use y≤y*.
Combining gives Ka*W≤(N+O)D₀/10. Applying the h estimate
again for both signs yields [H≤D₀](lean/NetSlowCoreBoundaryWindowLowInputRestLarge.lean).

If a*≤8D₀ then j≤9L. Take the [weighted sum](lean/NetSlowCoreBoundaryWindowLowInputRestLoad.lean)
of 383 with f=1/O and b+g=T. Its derivative is (T+f)j−Z,
so Z≤M/60 at its maximum. The coefficient of h is T+d+f,
the largest sensor coefficient. Comparing with any point costs
at most 2fM in the free output term. Since 1000f≤P≤T this
gives h≤M/50 everywhere.

Thus [all four cumulative sensor deviations](lean/NetSlowCoreBoundaryWindowLowInputRestBound.lean)
are bounded by M/40. At the extrema of the constrained integrator
the output equals Y. The reconstruction of 389 gives
M≤(9+2(1+Q/B+β))M/40≤33M/40. Hence M=0 and the transfer
estimate and totals give equality in all eight coordinates.
