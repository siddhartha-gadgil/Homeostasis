# Separating the two bounds for the storage test

Continue the notation in [373](373_storage.md). Write X = a²+z²+t²+h²+U²
and define the corrected dissipation

    Q = D + ε [−O h² + K v₀ U² + K y a U − (K v₀+N+O+2m) U h].

[NetSlowCoreGain](lean/NetSlowCoreGain.lean) verifies the exact expansion
of the correction and M²+U² ≤ 4X. If X and j both vanish, conservation
forces the full state to agree with v.

[NetSlowCoreAbsorb](lean/NetSlowCoreAbsorb.lean) proves `gain_global`.
For the same reference and positivity conditions as in 373, it suffices
to have L > 0 and constants ε,d satisfying on all admissible cores

    (W−ε h)² ≤ L d X,     Q ≥ d X,     424 L η² < d.

Indeed the drift is at most (W−ε h)j − L j² + (212 L η²−d)X.
Complete the square, retaining half the negative j² term. This also
handles X = 0 away from v. The Lean statement uses 212 L η² < d/2.

The next target is to choose d and ε from bounds on K v₀, K y and m.
Then bound W via −|h|/min(y,s) ≤ log(s/y) ≤ |h|/min(y,s) and choose L.
For uniform estimates as K varies, divide W and Q by K and take ε, d
and L proportional to K. This leaves coefficients depending on scaled
concentrations. This last parameter selection remains open.
