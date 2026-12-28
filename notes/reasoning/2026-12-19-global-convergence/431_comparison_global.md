# Uniform global stability with explicit chemical comparisons

[GrowthTest.abundance_global](lean/NetSlowCoreAbundantJetBiology.lean).
Under the rate bounds and initial conventions of [428](428_global_test.md),
there is a uniform positive H(P) such that R≥HE gives global asymptotic
stability for every m≥0 and **all** positive b,I,J,K provided

    (C≤F or F≤2D) and (O≥max(A,F) or N≥F+O).

The ATP comparison permits either relatively slow ATP binding or
substantial reversal of nucleotide binding compared with
autophosphorylation. The removal alternatives permit rapid catalytic
dephosphorylation or frequent release of bound OmpR-P without
dephosphorylation. They are sufficient rate comparisons, not a
calibration of where any strain lies. The abundance cutoff remains
existential.

The more general comparison_global also covers the two regions of
[127](127_finite_abundance.md) with either KE bounded by a specified
constant or 3CF≤2(D+F)(C+D+F). In particular one may replace the
ATP comparison by A≤F in the first region or A≤6F in the second
when this extra condition holds. For those additional branches
without either bound the earlier analytical argument still applies.

## Proof of the scalar inequality

The [one scalar](430_scalar_test.md) is affine in A. Its value at
zero is nonnegative. In the catalytic region check the endpoint
A=F if A≤F, otherwise A=O. Replace O by F plus a nonnegative
difference. In the latter case also put F=C plus a nonnegative
difference or D=F/2 plus a nonnegative difference. All coefficients
are [nonnegative](lean/NetSlowCoreAbundantJetRemoval.lean) after
writing U as V plus a nonnegative difference.

In the release region write N as F+O plus a nonnegative difference.
Subtract

    ABCO ((1−FU)²+(1−FV)²)/2.

With the same ordering of stage durations check the
[residual coefficients](lean/NetSlowCoreAbundantJetEscape.lean)
on either ATP branch or at A=6F. The [interpolation](lean/NetSlowCoreAbundantJetRegimes.lean)
and all coefficient signs are certified in Lean without an external
algebra checker. Apply the scalar theorem. Either ATP branch
implies the strong-binding sector comparison, so K is then unrestricted.
