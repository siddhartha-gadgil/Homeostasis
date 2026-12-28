# Uniform global stability when either protein is scarce

[uniform_axes](lean/NetSlowCoreAxisPairGlobal.lean) proves the main
theorem of [125](125_uniform_axes.md). Fix P≥1 bounding

    1/A, 1/B, 1/C, A/B, B/A, C/D, D/C, F, 1/F, O, 1/O.

There exists ε>0 depending only on P such that

    K min(E,R) < ε(N+O)

implies global asymptotic stability of the positive equilibrium. At
positive growth all nonnegative starts are allowed. At zero growth
require R>Y, prescribed totals and exclusion of the absorbing corner.
At each fixed parameter choice attraction is uniform on compact sets
of admissible starts. The closed boundary classification for R≤Y
is separate.

Thus arbitrarily rapid or slow phosphate
transfer cannot sustain oscillation when either protein is sufficiently
scarce on the removal binding scale. The condition uses the association
rate K and both exits N and O from the removal complex. The threshold
is existential. No claim is made about cellular concentrations. The
stronger replacement of E by the maximal mobile sensor pool in 125
remains separate, as does the general problem without scarcity.

[401](401_regulator.md) proved the regulator case. For scarce EnvZ,
[407](407_sensor_below.md) and [408](408_relative_growth.md) reduced
the growing case to the vicinity of the closed set point.
[409](409_uniform_trap.md) gives |y−Y|≤δY throughout any admissible
compact invariant core on failure, for arbitrary fixed δ>0 and
sufficiently small dosage, including at zero growth. By
[396](396_uniform_slow.md), J is bounded below.

## Pair comparison and the scalar coordinate

Use the [lift](../../../LeanTheory/Design/EnvZCopyLift.lean) of
[188](188_copy_projection.md) for the difference of any two states
on the core. Write X for its six readings, D₀ for the scalar
coordinate, H₀ for the fourth-index reading and z for feedback.
Then D₀=Δ(y+h)+H₀, X₃=−ΔZ with Z the mobile sensor pool, and

    D₀' = z−mD₀,
    z = −Kβ [(y₁−Y)Δa+a₂Δy].

Adjoin the [three physical readings](lean/NetSlowCoreAxisPairRows.lean)
Δh, Δ(a+h)/(1+ν), −Δt, each divided by a common large constant B₀.
For every oriented difference of lift entries and every scaled
physical reading r, maximize the [score](lean/NetSlowCoreAxisPairPeak.lean)

    r²−(D₀/p)²

over all pairs. Here p>0 is small. Suppose the maximum M is positive
and put λ=√(M+(D₀/p)²) at each pair. Every reading and every lift
difference has magnitude at most λ. Some reading equals λ at a
maximizing pair after orientation. Since X₀=0, the
[physical estimates](lean/NetSlowCoreAxisPairBounds.lean) give

    |ΔZ|≤λ,  |Δ(y+h)|≤2λ,  |Δa|≤3B₀λ,  |Δy|≤(2+B₀)λ.

These avoid dividing by either ρ or β. Choose ν small, B₀≥4/ν,
and d>0 small in terms of the kinetic window and the tolerance of
[410](410_time_contraction.md). The [uniform choice](lean/NetSlowCoreAxisPairUniform.lean)
ensures m≤d/4 and |z|≤pdλ/4 by shrinking both δ and the dosage.
Thus [|λ'|≤dλ/2](lean/NetSlowCoreAxisPairScale.lean).
At an active physical reading the [sensor equations](lean/NetSlowCoreAxisPairDrop.lean)
give r'<−dλ, contradicting stationarity of r−λ. This argument uses
the same weighted sensor comparison as 407 for two moving states.

## Contraction and collapse

Along two complete trajectories through the maximizing pair take

    Xᵢ/λ + ∫₀ᵗ J Δc(s)/λ(s) ds.

The [common translation](lean/NetSlowCoreAxisPairPath.lean) cancels
delivery exactly. Normalization and feedback introduce errors of
magnitude at most d. The last row reads H₀/λ with a shift of magnitude
at most p. For d and p within the tolerance of 410 the six translated
rows satisfy its hypotheses. Their diameter is always at most one,
so at time zero it is strictly less than one. Thus no lift difference
can attain λ either.

Consequently M≤0, giving the [Lipschitz estimate](lean/NetSlowCoreAxisPairGraph.lean)
for every pair and every lift difference, with constant 1/p relative
to D₀. The scalar coordinate therefore embeds the compact core into
the real line. At its extrema all lift differences have zero velocity.
The lift determines the state on the prescribed totals, so both
extrema are equilibria. Uniqueness [collapses the core](lean/NetSlowCoreAxisPairCollapse.lean).
The compact-core criterion now gives global asymptotic stability.
