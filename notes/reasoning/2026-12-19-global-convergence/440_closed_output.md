# Free OmpR-P crosses its set point at zero growth

[core_output](lean/NetSlowCoreBoundaryOutput.lean) proves the free-output
invariant-set assertion of [169](169_crossings.md). Take a nonempty
compact invariant set on the prescribed totals at zero growth, excluding
the positive equilibrium and with positive critical stock throughout.
Free OmpR-P attains values strictly above and strictly below the closed
set point. This is separate from the simultaneous excursions in
[439](439_closed_joint.md).

Suppose the output stays on one side. Pass to a minimal compact
invariant subset. Every trajectory there [returns](lean/NetSlowCoreBoundaryMinimal.lean)
arbitrarily late to every neighbourhood of every point of that subset.
The critical stock is monotone along each trajectory by the drift
identity, hence constant on the subset. Positivity of ADP-bound EnvZ
then forces the output to equal the set point everywhere.

Write a for ADP-bound EnvZ, h for removal complex, Z for a plus
free EnvZ and W for Z plus ATP-bound EnvZ. At fixed output y the
critical stock equals

    R - y + ratio a + (ratio + β) h + (1 - τ) Z + τ W.

All four weights are positive. Take separate maxima of a,h,Z,W.
The four peak inequalities of [Flat](lean/FlatBounds.lean) have
[zero weighted sum](lean/NetSlowCoreBoundarySlack.lean) at the set
point. Consequently at a maximum of Z the positive coefficients
of a,W,h in its balance force all three to attain their respective
maxima. The constant stock now forces all four quantities to be
[constant](lean/NetSlowCoreBoundaryFlat.lean). The one-sided h
theorem gives equilibrium, a contradiction.

This proof uses recurrence and extrema without a spectral decomposition.
Uniform margins and observation windows over parameter families remain
to be proved.
