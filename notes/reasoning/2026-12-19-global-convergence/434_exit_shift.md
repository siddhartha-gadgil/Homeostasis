# One shifted coefficient test for the total exit condition

For $N+O≥B+C$ and at least one of $A≤6F$, $C≤F$, or $F≤2D$,
[exit_score](lean/NetSlowCoreAbundantJetExitCompare.lean) proves
nonnegativity of the scalar in [430](430_scalar_test.md) evaluated
at $N+A/3$ in place of $N$. The shift is in the test alone, with no
change to physical reaction rates. The same shift works in all cases
of [173](173_finite.md), including slow ADP release.

Fix $K=N+O$. The shifted coefficient is affine in $O$, so it suffices
to check $O=0$ and $O=K$. At zero the unshifted test already works
for every total exit rate at least $B+C$, including $K+A/3$.
At $O=K$ and either ATP condition, interpolate in ADP release at
fixed shift for $A≤K$. For $A≥K$ subtract the square terms of 173.
When $C≥F$ and $A≤6F$, the shifted coefficient is quadratic in A.
On each of $[0,3F]$ and $[3F,6F]$ use the [bilinear expansion](lean/NetSlowCoreAbundantJetExitBlend.lean)
with endpoint and mixed coefficients. Each coefficient becomes
nonnegative on substituting nonnegative differences for the ordered
durations and rates. These are Lean polynomial calculations.

[exit_test](lean/NetSlowCoreAbundantJetExitTest.lean) gives all diagonal
signs and a uniform first derivative margin at every growth rate.
[exit_global_of_sign](lean/NetSlowCoreAbundantJetExitGlobal.lean)
combines this with [433](433_graph_global.md) for strong binding.
It is conditional on [ShorterSign](lean/NetSlowCoreAbundantJetExitLimit.lean).
The outstanding step is a differential upper bound by a continuous
storage derivative for $(a+σa')y'$ at $σ=1/(N+O+m+A/3)$ on the
bounded-binding limiting paths. [425](425_first_sign.md) has the
longer multiplier $1/(N+O+m)$. Both the positive-amplitude and
linearized paths must be covered.
