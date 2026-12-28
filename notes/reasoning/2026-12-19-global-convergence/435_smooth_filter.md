# Smooth correction for temporal Fisher information

The scalar estimate of [173](173_finite.md) has a smooth proof.
For positive $u$ let $G(u)=(u-1)^2/(u+2)$ and
$φ(u)=u\log u-u+1$. The second derivative of $2φ-3G$ equals
$2(u-1)^2(u+8)/(u(u+2)^3)$. Its value and first derivative vanish
at one, hence $3G≤2φ$. Also $u(G')^2≤3G$ by expansion. Since
$(u-1)^2=3G+(u-1)G$, [Young's inequality](lean/NetSlowCoreAbundantFisherScalar.lean)
now gives
\[
 ρ^2(u-1)^2≤3ρ^2φ(u)+r^2/(2u)+ρ\{ρ(u-1)G(u)+G'(u)r\}.
\]

For $z'=ρ(w-z)$ with positive $z,w,ρ$, take $u=w/z$ and $r=u'$.
Write $I(z)=z'^2/z$. Multiplying by z gives the
[pointwise estimate](lean/NetSlowCoreAbundantFisherFilter.lean)
\[
 I(z)≤3ρ^2\{φ(w)-φ(z)-φ(z)'/ρ\}
 +\{I(w)-I(z)-I(z)'/ρ\}/2 + (ρzG(u))'.
\]
Here the primes on composed functions denote time derivatives.
Lean proves the algebraic inequality in terms of the values and speeds,
including the exact entropy and information differences. Applying this
to the circuit still requires storage estimates for its upstream stages
and a separate quadratic argument at vanishing amplitude.
