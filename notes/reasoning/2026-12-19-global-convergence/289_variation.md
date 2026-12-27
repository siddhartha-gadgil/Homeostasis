# A bounded transverse variation at the last failing growth rate

[Variation.last_normal](lean/VariationLast.lean) strengthens [285](285_last.md)
for positive growth. Fix positive rates and a ceiling on OmpR total.
If convergence fails at positive growth for any positive dose within the bound,
take a greatest failing growth M across these doses. There is
a minimal equilibrium-free set on a basin boundary at M carrying an
integer-time orbit x and bounded v, τ with v nonzero somewhere and

$$
v_i \cdot f(x_i)=0,\qquad
v_{i+1}=D\phi_1(x_i)v_i+\tau_i f(x_{i+1}).
$$

Here the derivative is taken at fixed growth. Both the concentration
variation and the time correction have sup norm at most one. Thus
removing a shift in time still leaves a bounded variation in both
directions. This is the sampled transverse part of [156](156_last_failure.md).
It does not establish existence of a failure or the adjoint assertion.

## Proof

* [Flow](lean/VariationFlow.lean) uses Tau Ceti to construct a smooth flow
  by cutting off the field outside a neighbourhood of the physical region,
  adjoining growth as a frozen coordinate. The derivative solves the
  variational equation along the physical orbit. The conclusion holds for
  every such extension. [Interior](lean/VariationInterior.lean) and
  [Box](lean/VariationBox.lean) give a neighbourhood of a returning point
  where higher growth excludes nonconstant periodic trajectories.
* [Cycle](lean/VariationCycle.lean) joins successive orbit segments with
  independent changes to travel time and initial concentrations. The phase
  equation enforces orthogonality at each starting point.
  [Approx](lean/VariationApprox.lean) uses recurrence to make all matching
  errors arbitrarily small. Any nearby zero at slightly higher growth
  would close an orbit, contradicting convergence.
* [Gain](lean/VariationGain.lean) applies the quantitative inverse theorem.
  [Uniform](lean/VariationUniform.lean) and [Matrix](lean/VariationMatrix.lean)
  give one approximation radius for arbitrarily many segments, using the
  maximum norm. [Singular](lean/VariationSingular.lean) concludes that the
  linearized matching equations have arbitrarily small residual on unit vectors.
* [Limit](lean/VariationLimit.lean) and [Chain](lean/VariationChain.lean)
  recenter at a maximizing index and use compactness of a two-sided product.
  [Normal](lean/VariationNormal.lean) separates the time and concentration
  derivatives. If every concentration variation vanished, the nonvanishing
  velocity would force the time corrections to vanish too.

Replay locally with the extended `lean/check_chemical.sh --center` check.
