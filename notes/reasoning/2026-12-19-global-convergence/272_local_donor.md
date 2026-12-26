# Free donor at the mixed peak

Under the abundance and stimulated output hypotheses of [271](271_reweighted.md)
we can allow 40h≤a. A sufficient rate test is 12kR≤Q. The ratio h/a
compares the removal complex with free ADP-bound sensor. There is no
measured upper bound on that ratio assumed to follow from the output band.

## Localization

In the signed mixed estimate let v maximize |ΔZ| with sign ε. The
donor coefficient p(v) is needed only when εΔX(v)<0. For ε=−1
conservation gives p(v)≤G(v)<G. For ε=1 this point maximizes Z
itself, so r(v)≥0.83r. The stationary mixed equation yields

    0.83 w G(v) ≤ n(A+m) X(v).

If G(v)≥G then X(v)≤a+h≤1.025a and n(A+m)a≤wG.
Thus p(v)≤1.235G. The previous argument transported an estimate
from a signed maximum to every point, losing a factor (1+n)/n.

## Closing estimates

Use [271](271_reweighted.md) with kR≤0.106Q and X₀−H≤5.13aB. Then

    H≤0.187EB,   H≤0.63aB,   nH≤0.143naB+1.22EB.

At the absolute residual peak u the signed free output change is at least
1.37yB. The mixed gap is at least (10.9+2θ)EB, covering twice the
mixed correction and 1.4EB. The localized donor estimate gives
Ed≤0.82aGB since 0.52·1.235·1.025+0.143·1.03<0.82.
For positive sign and B≤0.11 use d≤0.091a and H≤0.63aB.
For larger B use nX(u)≥0.83na+1.22EB and B≤1.2.
Either way a(u)≥0.63a and 0.63·1.37>0.82. For negative sign
split the cost estimate at c=0.7. The contradiction is as in 271.

## Lean

[SignedPeak](../../../LeanTheory/Design/EnvZDrivenSignedPeak.lean)
proves signed_mixed_local. [Reweighted](../../../LeanTheory/Design/EnvZDrivenReweighted.lean)
proves top_donor, fortieth_global, fortieth_test and fortieth_example.
The example has h/a=0.022 and fails both tests of 271 with n=20
and Oh=10.47. This demonstrates strict enlargement of the sufficient
conditions. It is a synthetic equilibrium.
