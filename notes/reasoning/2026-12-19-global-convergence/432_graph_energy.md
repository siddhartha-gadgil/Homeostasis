# Dissipation for the strong-binding graph

The limiting constraint gives $a=φ(d)$ where $d=a-y$. Only $d$ needs
to be differentiable. If the partial delivery jet $X$ represents
$ACF a$ and $ACF y$ by coefficient vectors $p$ and $Y$, set
$b=∂(Y-p)$. The product of the two readings is then
$-(ACF)^2 a d'$. Subtracting the quadratic boundary form from
$-(ACF)^2∫_0^d φ(r)dr$ gives a function whose derivative is the
diagonal dissipation. See [graph_energy_deriv](lean/NetSlowCoreAbundantJetGraphEnergy.lean).

[graph_sign](lean/NetSlowCoreAbundantJetSlope.lean) proves every diagonal
entry is nonnegative for $A≤6F$ or either ATP condition from
[431](431_comparison_global.md). The first derivative coefficient
is at least $O[B(D+F)]^2>0$. Indeed the diagonal equals the slope
in the auxiliary dissociation parameter $N$ of the finite certificate.
The shift of $p$ paired with $p$ contributes zero to that slope.
Apply the finite test for every $N≥F+O$ and retain the term linear
in $N$ in the strict margin. This argument imposes no restriction on
the physical dissociation parameter.

[PartialChain](lean/NetSlowCoreAbundantJetPartial.lean) extends missing
derivatives at each point by affine functions, preserving all entries
used in the boundary form. [supports](lean/NetSlowCoreAbundantJetSupport.lean)
checks cancellation of the highest coefficient in $Y-p$ even when a
stage vanishes. Four derivatives of the lift suffice in that case,
and five suffice otherwise.

The remaining steps are to construct this jet on each limiting path
and exclude nonconstant complete paths using the strict first derivative term.
