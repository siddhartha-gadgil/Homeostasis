# 481. Only relative ATP binding matters for the sufficient condition

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
The conclusion of 480 holds under

    max(A,F) ≤ q,   2C ≤ D+F,   min(B,J,O) ≥ 20q,
    R ≥ Y + 63E.

The ceiling C ≤ q is removed. In particular, ATP exchange can become
fast relative to the two catalytic exits while the ATP capture to loss
ratio stays bounded. The theorem concerns a fixed extracellular
environment and does not assert adaptation to time-varying ATP.

**Proof.** At equilibrium write t for ATP-bound EnvZ, z for free
EnvZ, a for ADP-bound EnvZ and h for the removal complex.
The [flux balances](lean/NetSlowCoreBoundaryWindowFastFlux.lean)
give 2t ≤ z and Bz = Aa+m(a+h), while (O+m)h ≤ qt.
Consequently 39qt ≤ (q+m)a. With ρ=(q+m)/O this gives
[39Ky* ≤ q+m+Nρ](lean/NetSlowCoreBoundaryWindowMobilePeak.lean).
For m ≤ q/5, ρ ≤ 3/50 suffices for 100Ky* ≤ N+O.
For m ≥ q/5, set the fourth weight to 110+3ρ as in 479.
Then 3(q+m)+14.8q < 110m.

In the growing [balanced observable](lean/NetSlowCoreBoundaryWindowExcessGrowing.lean)
one has γ(D+F+m)=F. Thus γC ≤ F/2, controlling both the
correction coefficient and the production flux independently of C.
The remaining estimates use the cancellation from 478.
