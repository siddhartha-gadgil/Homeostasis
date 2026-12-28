# Global stability in regulator excess with unrestricted binding

[full_comparison_global](lean/NetSlowCoreAbundantJetGraphGlobal.lean)
establishes both rows of [127](127_finite_abundance.md) under the
rate bounds and initial conditions of [428](428_global_test.md).
For sufficiently large R/E, either of the following suffices at
every growth rate with arbitrary positive b,I,J,K.

* O ≥ max(A,F) and at least one of A ≤ F, C ≤ F, F ≤ 2D.
* N ≥ F+O and at least one of A ≤ 6F, C ≤ F, F ≤ 2D.

The ADP-release comparisons now apply even for arbitrarily strong
binding of OmpR-P. No numerical abundance cutoff is inferred.
More generally, extended_global adds A ≤ 6F to the alternatives
accompanying the [scalar test](430_scalar_test.md).

## Closing the strong-binding argument

With positive transfer lag, construct the auxiliary lift g and use
g' = j − m g with delivery flux j. The [partial chain](lean/NetSlowCoreAbundantJetGraphChain.lean)
differentiates j three times, and a fourth time when both transfer
stages persist. Set unused entries to zero. The
[pooled rows](lean/NetSlowCoreAbundantJetGraphRows.lean) recover the
two concentrations required in [432](432_graph_energy.md).

On a translated path with zero dissipation, g' vanishes. The mean
value theorem and the translated derivative equations make the entire
chain constant. The readings, donor pool, complex equation and totals
then force all concentrations to be constant. The sign and zero-growth
link survive closure, so [static rigidity](lean/NetSlowCoreAbundantJetGraphRigid.lean)
forces the translated path to vanish. Applying the two-sided argument
at the top and bottom energy levels excludes every normalized
[limiting excursion](lean/NetSlowCoreAbundantJetGraphCollapse.lean).
This supplies a uniform threshold for strong binding when A ≤ 6F.
The finite-binding scalar test covers the complementary range.
