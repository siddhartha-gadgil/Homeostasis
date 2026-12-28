# A kinetic test independent of the growth rate

[GrowthTest.uniform_global](lean/NetSlowCoreAbundantJetUniform.lean)
has the same bounds, abundance requirement, alternatives and initial
conditions as [428](428_global_test.md). Replace its test at a
specified dilution rate by the following sufficient condition for all
m≥0. The new test requires no separate margin. It still uses the actual
regulator total R via ℓ and ℓτ. It makes no assumption that kinetic
rates or protein totals actually stay fixed across growth conditions.

Keep m indeterminate in the six nontrivial diagonal entries d₁,…,d₆.
Check that the coefficients of m^j are nonnegative for each dᵣ and
0≤j≤12−2r. These 36 numbers are given in the Lean
[table](lean/NetSlowCoreAbundantJetMinors.lean) by linear combinations
of minors of the two vectors of coefficients in s of (s+N+O)Zs
and Q. The second vector is for Q before multiplication by w.
The [change of origin](lean/NetSlowCoreAbundantJetDenominator.lean)
s=m+w recovers exactly the previous diagonal entries. The constant
coefficient of d₁ is

    (N+O) B(D+F) (O T₀ + ACF) ≥ (OBF)² ≥ P⁻⁶.

This [automatic margin](lean/NetSlowCoreAbundantJetMargin.lean)
is uniform even if N approaches zero. The kinetic comparisons in
[127](127_finite_abundance.md) are intended to certify the table
without evaluating the entries. Their proof is a further step.
