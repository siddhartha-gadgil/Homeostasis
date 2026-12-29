# 479. No upper bound on removal-complex dissociation

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
The global stability conclusion of 477 holds under just

    max(A,C,F,I) ≤ q,   2C ≤ D+F,   min(B,J,O) ≥ 20q,
    R ≥ Y + 63E.

The association constants b,K and the two dissociation rates D,N are
unrestricted within these conditions. Increasing N makes a bound
regulator less likely to be dephosphorylated before dissociating.
The threshold Y then rises. The conclusion concerns convergence
when the stated regulator reserve is still present.

## Accounting for rapid dissociation

Write ρ=q/O. At equilibrium O h* ≤ q T* and 19 T* ≤ a*, where
T* denotes ATP-bound EnvZ and a* the ADP-bound species. Thus
[19 K y* ≤ q + Nρ](lean/NetSlowCoreBoundaryWindowMobilePeak.lean).
In particular 100 K y* ≤ N+O, since ρ ≤ 1/20.
This relative bound suffices in the tilted estimates. For H ≥ 2M,

    K y* Z − (N+O+m+K y*)H ≤ −(33/2) q H

using |Z| ≤ 35M. The negative-H estimate follows by reversing signs.

Raise only the U weight to 110+3ρ. When m ≥ q/5 this adds just
3q to the G comparison. In the U comparison the term −3ρ N
absorbs the N-dependent part of 35 K y*. Indeed 35/19 < 2.
The [two strict comparisons](lean/NetSlowCoreBoundaryWindowMobileQuick.lean)
follow from 110m ≥ 22q and the ATP weight at most 14.8.
The remaining arguments are unchanged.
