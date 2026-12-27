# 359. Joint variation of both binding rates, all totals and turnover

Fix any M>0 and a compact positive interval [u,v] for the nine first-order
rates. There is one σ>0 such that

    k₉I ≤ M,    k₆E < σ

imply global asymptotic stability for every positive pair of totals E,I,
all positive association rates k₆,k₉ and all growth rates m≥0 with the
usual admissible starts and uniform attraction on compact sets at fixed
parameters. At zero growth require I>Y and exclude the absorbing corner on
the prescribed class. See [box](lean/NetAllCaptureBox.lean).

The products are upper bounds on rates of transfer binding per free OmpR
and removal binding per ADP-bound EnvZ, respectively. Total abundances,
association constants and their ratios can vary without separate bounds.
The first-order rates may vary independently within the interval. The
theorem does not require k₉I to be small. The allowable transfer cutoff
depends on its ceiling M, and may be very small.

## Computing the cutoff

For fixed first-order rates use the [358](358_all_growth_capture.md)
formula with the two association constants replaced by 1 and the
regulator total replaced by M in fixed units. This evaluates a scalar
bound only. The actual kinetics, totals and threshold Y stay unchanged.

Indeed the [stock estimate](lean/NetWeakCaptureGlobal.lean) and
[all-growth test](lean/NetAllCaptureGlobal.lean) work with any ceiling
R≥I in the constants. In the two regimes compare mE with Rρ(R).
At low synthesis both free regulator concentrations are ≤R. In the
[high supply proof](lean/NetAllCaptureScale.lean), the cost Q and
fee H at I are no larger than at R and b(I+E)≤b(R+E).
No monotonicity of the final cutoff in R is assumed.

Take R=M/k₉. The [normalization identity](lean/NetAllCaptureNormalize.lean)
shows the formula depends on the binding parameters and R only through
k₉R. Its value is [continuous](lean/NetAllCaptureRange.lean) in the
remaining positive rates. Compactness gives a strictly positive minimum
on the box, without a numerical minimization or any claim that the
minimum occurs at a vertex.

The nineteen affected modules replayed with warnings as errors. The
thirty-three printed axiom checks used propext, Classical.choice and
Quot.sound only.
