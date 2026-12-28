# Uniform global stability under slow effective phosphate transfer

[uniform_slow_transfer](lean/NetSlowCoreThinUniform.lean) completes
the theorem of [123](123_uniform_slow.md) by a planar argument.

For every P≥1 bounding

    1/A, 1/B, 1/C, A/B, B/A, C/D, D/C, F, 1/F, O, 1/O

there exists δ>0 such that

    η = min(J, b(E+R)J/(I+J)) < δ

implies global asymptotic stability of the positive equilibrium.
All rates and totals are positive. At positive growth all nonnegative
starts are allowed. At zero growth require R>Y, the prescribed totals,
and exclusion of the absorbing corner. Attraction is uniform on compact
sets of admissible starts at fixed parameters.

The same cutoff works for arbitrary growth and protein dosage, with
no upper bound on either nucleotide exchange speed and no restrictions
on the removal complex dissociation rate N or association K beyond
positivity. It covers both slow catalysis and weak successful transfer
through binding followed by competition between catalysis and release.
The statement concerns long-term stability. It supplies no calibrated
threshold, relaxation time or evidence that a particular strain meets
the condition.

## Completing the planar argument

The closed proof is [389](389_closed_uniform.md). At positive growth
suppose failure. By [395](395_planar_core.md), on every compact invariant
core the four mobile sensor differences have sum of magnitudes at most

    planarSlope(P) η D,     D=|Δu|+|Δc|,     u=y+h,

and I+J+m+b(r₁+p₂) is O(η) on pairs. Since η≤J, these estimates
give the required bounds in units of J.

The key to uniformity in removal is to use λ=βK, where β=O/(N+O),
in the product estimates. We have λY≤P⁵. By [392](392_linear_failure.md),
Z=O(ηY), and u≤3Y. Moreover (J+m)c≤(F+O+m)max Z by the
[delivery estimate](lean/NetSlowCoreThinPeak.lean). Therefore

    λZ=O(J),    λu=O(1),    λc=O(1),    m=O(J).

The [auxiliary rate vector](lean/NetSlowCoreThinEffective.lean)
substitutes λ for K only inside algebraic estimates. The velocity,
equilibria and invariant sets are those of the original system.

Write L for the linear lag of [365](365_corrected_output.md) with
sum of coefficients b₀+g+d bounded by delayLimit(P). Use

    v=u−βh−λuL,
    v'=Jc−mv−λu(b₀+g)(Jc+mE)+λ(ah−u'L).

The last term has pairwise difference O(J²D) by applying the old
remainder estimate with λ. The old coordinate estimate with λ and
unit factor on h controls u−h−λuL. Restoring (1−β)h costs at most
one additional sensor difference. Thus |Δv−Δu|=O(JD).
See [effective_signs](lean/NetSlowCoreThinEffectiveSigns.lean).

The [uniform secant inequalities](lean/NetSlowCoreThinSigns.lean)
now give a corrected embedding (v,c) with upper slopes J/4 and −J/2
along horizontal and vertical fibers. Their sum is negative. Use the
[compact-set Green theorem](366_no_cycles.md) to exclude repeated
points of nonconstant complete trajectories and the
[almost-return bound](367_excursions.md) and [rigidity argument](368_slow_global.md)
to exclude injective complete trajectories. All points are therefore
stationary. Uniqueness collapses every core, contradicting failure.
