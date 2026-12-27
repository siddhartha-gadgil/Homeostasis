# Both sampled obstructions survive fixing protein abundance

[Variation.last_class](lean/VariationClass.lean) strengthens
[290](290_adjoint.md). Write C for the EnvZ and OmpR totals map and
A for the derivative of the time-one flow at fixed growth. On the
hypothetical boundary set, [differentiating](lean/VariationMass.lean)
the physical relaxation law in a neighbourhood gives
$CA=e^{-m}C$. The derivative is onto by the reverse-time flow identity.

The [normal sequence](lean/VariationRestriction.lean) is tangent to
fixed totals. Indeed the time corrections contribute zero to C, so
$Cv_{i+1}=e^{-m}Cv_i$. Boundedness in the past forces all these
totals to vanish.

The adjoint detects at least one redistribution of the existing
protein pools. Otherwise $z_0$ would vanish on the kernel of C.
Since A maps this kernel onto itself, all future covectors would
vanish there too. For each concentration perturbation u this gives
$z_i u=e^{-m}z_{i+1}u$ for nonnegative i. Boundedness in the future
would force $z_0=0$, a contradiction. Positive growth is essential
to both decay arguments.
