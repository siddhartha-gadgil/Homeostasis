# 508. Growth limits the donor available for transfer

[Lean theorems capped_bind and growth_bind](lean/NetSlowCoreBoundaryWindowLowInputSlowBind.lean).
In 507 keep the same rate ratios, low supply test and admissible starts.
Write Qₘ = CF/(D+F+m). One may replace the last two tests by

    b(R+P) ≤ q(I+J+m),    jbP ≤ q(G+m),

where P = E is always allowed. For m > 0 one can take
P = min(E,Qₘ E/m), choosing whichever branch is smaller.
Equivalently the theorem accepts any P ≥ E or, for positive
dilution, any P satisfying mP ≥ Qₘ E.

A simple sufficient form at m > 0 with a possibly smaller cutoff is

    Q ≤ q min(A,O),    bR ≤ q(I+J+m),    b Qₘ E ≤ q m².

The last test does not bound bE independently of supply. In particular,
for fixed m > 0 and fixed positive E,R satisfying the binding test on
R, decreasing C sufficiently enforces both supply tests, even if
bE is large compared with m and I+J. The conclusion is model stability,
not a measurement of a growth threshold or a guarantee of rapid relaxation.

[Proof of the cap](lean/NetSlowCoreBoundaryWindowLowInputRare.lean).
On a compact invariant core, at the maximum of ATP-bound EnvZ t,
(D+F+m)t ≤ CE. At the maximum of free phosphorylated EnvZ p plus
transfer complex c, the exact balance m(p+c)+Jc = Ft gives
mp ≤ Qₘ E throughout the core. In the donor comparison use p ≤ P.
At the peak of the absolute transfer complex deviation retain m
on the left, obtaining (I+J+m)|Δc| ≤ b(R+P)M. The rest of 507 applies.
For the sufficient form take P = Qₘ E/m, halve the cutoff and use j ≤ 1.
