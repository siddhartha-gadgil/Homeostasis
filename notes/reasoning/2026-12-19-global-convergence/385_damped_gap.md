# Compactness of energy extrema with independent exchange speeds

Continuing [384](384_damped_output.md), the free output deviation Y
normalized by the peak magnitude M satisfies Y ≥ −ε/2 whenever
4(η+N+K y*) ≤ ε K a*. For a*≤2M use nonnegativity of free output.
Otherwise at an absolute peak of Y one has a≥a*/2 and the free output
balance gives Ka|Y|≤η+N+Ky*. See [damped_floor](lean/NetSlowCoreDampedFloor.lean).
With η≤Oε/2 the existing clip_pool then gives U≥−ε.

For x the normalized ADP-bound sensor deviation and p=min(2,a*/M),
take s=p/O and r=d/(N+O). In the normalized energy of 384, the added
square retains enough loss to control (x+p)Y²/2 when 0<d≤1 and
3(N+O)≤d²Ka*. See [damped_gain](lean/NetSlowCoreDampedGain.lean)
and [damped_drift](lean/NetSlowCoreDampedDrift.lean).

The [compact gap](lean/NetSlowCoreDampedGap.lean) uses nine coefficients
[scaled by the sensor weights](lean/NetSlowCoreDampedScale.lean).
At zero error, loss at the energy maximum forces x,z,t to vanish.
Since p is bounded below, U and Y also vanish there. At any second
point the energy controls the squared mobile deviation and pooled
output, even when the first two sensor energy coefficients vanish.
This excludes any fixed positive lower bound on either pooled deviation
at the second point for sufficiently small error.

The gap lemma is conditional. Applying it to the entire large-pool regime
still requires a normalized second point, uniform coefficient bounds
and verification of the small-error assumptions.
