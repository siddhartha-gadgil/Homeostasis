# 518. Delivery limited by either protein pool at arbitrary occupancy

[Theorem reserve_capacity_global and corollary regulator_capacity_global](lean/NetSlowCoreBoundaryWindowLowInputReserveCapacity.lean).
Use the notation of 517, with G=2+Q/B+β, H=max(8,16/(OP)).
Define

    Φ = min(J min(E,R), bERJ/(I+J)),
    D = P+max(4(P+1/O),16/O).

For positive rates and totals the following conditions suffice:

    100 G (T+1/O) (2+H) η ≤ 1,      16 G K D Φ ≤ N+O.

For each positive dilution the unique positive equilibrium is globally
asymptotically stable from all nonnegative starts. At zero dilution require
R>Y, prescribe both totals and exclude the absorbing corner. Attraction
is uniform on compact subsets of admissible starts at fixed parameters.

The transfer-speed condition is unchanged from 517. The second test
is weaker since D≤(2+H)P and Φ≤ηE. The transfer complex contains one
molecule of each protein. Its delivery rate Jc on the invariant core
is limited by both pools and by the effective association supply.
This explains why Φ can replace ηE even though dilution feeds free
sensor at rate mE. In particular replace η by J and Φ by JR for a test
independent of E and of transfer association and dissociation. At fixed
R and sufficiently slow catalysis this permits arbitrary sensor abundance
without restricting the closed ratio h*/a*. Neither cutoff is calibrated.
The qualitative result 371 already used Φ for fixed sensor rates. Here
both tests are explicit and allow the sensor rates to vary.

## Combining two sensor bounds

The large-growth argument of 517 is unchanged. At lower growth take
L=max J|Δc| on the compact core with equilibrium adjoined. The
[delivery bound](lean/NetSlowCoreSpeed.lean) gives L≤Φ and Oh*≤Φ.
The supply bound of 517 gives m≤O/2 because G≥2. If

    a* ≤ max(4(P+1/O),16/O) Φ,

then 16 G K(a*+PL)≤N+O and the midpoint argument of 517 applies.
Otherwise [the equilibrium balance](lean/NetSlowCoreBoundaryWindowLowInputMidpointWindow.lean)
K a* y*=(N+O+m)h* gives

    4(P+1/O)L ≤ a*,    10h*≤a*,    10Ky*≤N+O.

Thus the branch with a large equilibrium reserve has low relative
occupancy even if OP is small.

Put B₀=N+O, U=max|Δy|, d=(P+1/O)L. For either sign s put
hₛ=max sΔh. At the signed h peak we have sΔa≤PL and
y≤y*+U. Since PL≤a*/4 the
[response inequality](lean/NetSlowCoreBoundaryWindowLowInputMidpointSwing.lean) gives

    B₀ hₛ ≤ Ky* PL + (5/4) K a* U.

Take s opposite to the deviation at an absolute y peak. There
sΔh≥−L/O and K sΔ(ay)≥−B₀ L/O by the
[pooled and free output balances](lean/NetSlowCoreBoundaryWindowLowInputRestOutput.lean).
Also sΔa≤hₛ+d. If s=−1 then hₛ≤h* and 2(hₛ+d)≤a*.
Hence K sΔ(ay)≤Ky*(hₛ+d)−K a* U/2. Together these inequalities
give K a* U≤3 B₀ d. The response inequality for either sign now gives
hₛ≤4d. The [sensor bound](lean/NetSlowCoreBoundaryWindowLowInputMidpointSensor.lean)
is therefore again 5(T+1/O)L, so the same global proof applies.
