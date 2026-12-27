# Profile stability down to zero dilution

[ClosedProfile.cone](lean/NetClosedProfileGlobal.lean) extends the general profile
theorem of [352](352_uniform_partition.md) to all m ≥ 0 with one common
reference neighborhood. The profile must be a positive equilibrium with the
prescribed totals. At zero growth restrict starts to that class and exclude
the absorbing state with all sensor in donor form and all regulator in free
phosphorylated form. This gives dynamical attraction to the undiluted robust
output in this family. No common relaxation rate as m tends to zero follows.

At m = 0 the explicit dilution dissipation disappears. On a compact invariant
core the free regulator is strictly positive by [free](lean/NetClosedProfile.lean).
At a zero minimum both complexes would vanish and all regulator would be free
phosphorylated. Positive ADP-bound sensor would then produce the removal
complex at a strictly positive rate, impossible at its minimum.

[Margin](lean/NetClosedProfileMargin.lean) keeps one strict vertex of the
partition certificate by compactness of the unit sphere. In the normalized
rows the vertex has d=i=n=0, z=1 and free pools (amount p,0). All other
vertices are nonnegative. The strict vertex has positive interpolation
weight (1-d)(1-i)(1-n) z r'/amount p with z=1/L and r' the normalized
free regulator. See [interpolation](lean/NetClosedProfileStrict.lean)
and [row](lean/NetClosedProfileRow.lean).

The resulting strict derivative of the [quadratic](lean/NetClosedProfileEnergy.lean)
away from equilibrium suffices without proving positivity of the form.
At both [extrema](lean/NetClosedProfileExtrema.lean) on the core a complete
trajectory has derivative zero. Both extrema must therefore occur at the
same equilibrium. The form is constant on the core and every point is the
equilibrium. The existing compact core criterion gives stability and
uniform attraction on compact subsets of admissible starts.

All ten modules replayed with warnings as errors and eleven printed axiom
checks passed with propext, Classical.choice and Quot.sound.
