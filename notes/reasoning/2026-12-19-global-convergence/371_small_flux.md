# 371. A slow transfer and small flux theorem without a pool bound

[Lean theorems](lean/NetSlowCoreFluxGlobal.lean). Fix the seven positive
rates A,B,C,D,F,N,O of [361](361_slow_certificate.md). There is δ > 0
such that global asymptotic stability holds whenever

    η = min(J, b(E+R)J/(U+J)) < δ,
    kP = k min(J min(E,R), bERJ/(U+J)) < δ.

The rates b,U,J,k, totals E,R and growth m > 0 can otherwise vary
independently. All nonnegative starts are allowed. At m = 0 require
R > Y and the prescribed totals excluding the absorbing point p=E,
y=R. Attraction is uniform on compact sets of admissible starts at
fixed parameters.

This removes the condition kP ≤ MJ of [370](370_smaller_pool.md).
For example at fixed k and b both pools may grow like J to the power
−1/2 while U tends to zero as fast as J. Both tests then hold for
sufficiently small J although the maximum amount of transfer complex
allowed by the totals diverges. Slow phosphate delivery can therefore
stabilize the output even when a large amount of sensor can be trapped
in a long-lived complex. The flux test uses an upper bound on a compact
invariant set. It is not a measured initial or equilibrium flux.
No uniform settling time, numerical δ or bound on transient excursions
is asserted.

## Reduction to small sensor variation

First take J and kP small. For failures let s=max(J,kP).
The [linear scale estimate](lean/NetSlowCoreLinear.lean) with q
proportional to s gives kmE=O(s). Then ky≤H for a fixed H by 361,
and kZ=O(s) by [the sensor balance](lean/NetSlowCoreScaled.lean),
Z=a+z+t+h. The estimates apply on any admissible compact invariant core.

Take a pair maximizing M=|Δa|+|Δz|+|Δt|+|Δh|+|Δy| on this core.
At a pair maximizing |Δc| the transfer equation gives
[|Δc|≤M](lean/NetSlowCoreExtrema.lean). In fact the forcing is bounded
by b(r₁+p₂)M and the damping is at least this coefficient.
At a pair maximizing the weighted sensor difference from 361,
its signed supporting functional has zero derivative. The sensor
inequality gives

    |ΔX|₁ ≤ (t₀+g)J M + (2w+f)ka M,    X=(a,z,t,h)

there, with the weights of 361. The norm comparison thus makes
[|ΔX|₁≤L M on all pairs](lean/NetSlowCoreSwing.lean) for any prescribed
L>0 once s is [small enough](lean/NetSlowCoreQuiet.lean).

## A comparison with the midpoint

Use V,d,β and lag L₀ from [365](365_corrected_output.md).
If M>0 order the maximizing pair by decreasing y and let T be the
midpoint of its two y values. Set w=y+(1−β)h−βkT L₀. Choose L so
small that the y gap is at least 3M/4 and on all pairs
|Δw−Δy|≤M/8. At a maximum x and minimum z of w we have
y(x)−T≥M/4, T−y(z)≥M/4 and w(x)−w(z)≥M/4.

At both extrema the identity from 369 gives

    (1−βkTV)Jc = m(w+βkTVE) + βka(y−T).

[Subtracting](lean/NetSlowCoreTiltGap.lean) and using |Δc|≤M yields
m+βka(x) ≤ WJ for W=4(1+HV). Thus if the reverse strict inequality
holds everywhere, [the core is a singleton](lean/NetSlowCoreTiltCollapse.lean).

## Forcing a minimum amount of ADP-bound sensor

The remaining case is m≤WJ. Take J small enough that m≤1. For any
fixed K>0 we may assume kP>KJ, since 370 covers the complementary
case. Hence kE,kR>K. Choose n positive so large that

    W(A+H+1)(B+C+1) ≤ β B n,

then take K≥max(2(n+1+H),4(1+W)n).
If kc≤n at a minimum of c, then kZ≤1 and ky≤H give p≥E/2 and
r≥R/2. Thus bER≤4(U+J+m)c. The definition of P now gives
kP≤4(1+W)nJ, a contradiction.

Consequently kc>n everywhere. At minima of z and a, respectively,

    (B+C+1) min z ≥ J min c,
    (A+H+1) min a ≥ B min z.

These [three minimum estimates](lean/NetSlowCoreFill.lean) give
βka>WJ throughout the core, as required. This proves the theorem for
small J and kP. If J is at least the resulting cutoff then U+J has
a positive lower bound, so the effective-speed version follows from 361.

The remaining slow-J case has kP bounded away from zero along a sequence
of failures. In particular both scaled pools would have to grow at
least as fast as 1/J.
