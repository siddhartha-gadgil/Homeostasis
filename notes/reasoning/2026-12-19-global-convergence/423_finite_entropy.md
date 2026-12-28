# Uniform interiority and the differential entropy identity

In [422](422_finite_motion.md) multiply concentrations by the removal
association rate K. The [reference state](lean/NetSlowCoreAbundantFiniteReference.lean)
satisfies all five pooled balances since K times the capture error
tends to zero. Adding the normalized deviations multiplied by ρ to
that reference gives the [absolute trajectory](lean/NetSlowCoreAbundantFiniteAbsolute.lean)
for the seven retained species. The fourth index records the
complementary pool at equilibrium and is unused in this argument.

## ADP-bound EnvZ is bounded away from zero

Write a,z,t,h for absolute scaled ADP-bound, free, ATP-bound and
removal-complex sensor amounts. If a vanishes at some time, its
derivative is zero there, so Bz+(N+O)h=0. Thus z=h=0. At the minimum
of z the free sensor equation gives Dt+j+mE=0 with E the scaled
sensor total. The [nonnegative transfer flux](lean/NetSlowCoreAbundantFiniteFlux.lean)
j can vanish only if the whole donor pool vanishes. For positive
lag this follows from the flux equation and the derivative at a
minimum of j. At zero lag the pool vanishes identically. Hence
[all sensor would be absent](lean/NetSlowCoreAbundantFiniteInterior.lean),
contradicting the positive total.

The [translation argument](lean/NetSlowCoreAbundantFiniteTranslate.lean)
passes continuous differential identities through every point of the
compact closure of the deviations. Applying the same argument at a
minimizer gives a [positive lower bound](lean/NetSlowCoreAbundantFiniteFloor.lean)
on a for each limiting path. This does not give a common concentration
bound across all parameter choices.

## A pointwise identity

Put η=1/(N+O+m), Y=η times the absolute scaled free OmpR-P,
D=−(a+h)' and r=a'. Then aY=h+ηh'. The
[storage function](lean/NetSlowCoreAbundantFiniteStorage.lean)

    S = aY − (a+h) log a + a − η²r²/(2a)

satisfies the [exact differential identity](lean/NetSlowCoreAbundantFiniteEntropy.lean)

    S' = (a+ηr)Y' + η(h+aY)(r/a)²/2
         + D log a + η²(D'−Dr/(2a))r/a.

This retains the total derivative in [23](23_derivative.md).
The second term is nonnegative. The last two terms together still
require a dissipation argument for the transfer system. The first
term requires a separate sign estimate. At ρ=0 the absolute path
is constant and the normalized linear equations remain essential.
