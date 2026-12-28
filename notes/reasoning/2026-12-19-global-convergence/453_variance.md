# A uniform variance gap from Poincaré recurrence and finite sampling

On any compact physical parameter range as in [452](452_eight.md)
there is δ>0 such that for every invariant probability μ on the
nonnegative class with the prescribed totals, every individual species
i and every real a,

    ∫(xᵢ−a)² dμ ≥ δ μ{x : velocity(x) ≠ 0}.

See [weighted_gap](lean/NetSlowCoreBoundaryVariance.lean) and
[gap](lean/NetSlowCoreBoundaryVarianceGap.lean). In particular an
invariant law assigning no mass to equilibria has variance at least
δ in every species. This proves the minimum fluctuation assertion
of [35](35_gap.md) even across zero growth and varying rates and
totals. It controls fluctuations of the deterministic dynamics under
an invariant law. It gives no lower bound on experimental noise.

Use the exact common margin e and finite offsets T of [452](452_eight.md).
For μ-almost every initial point x, the time-one map returns
arbitrarily close to x at arbitrarily late integers
([Law.returns](lean/NetSlowCoreBoundaryLaw.lean)).
A recurrent nonstationary point cannot converge. At zero growth
on or below threshold its omega set would consist only of the
stationary corner, impossible. Otherwise it is admissible and
witnesses failure ([recurrent](lean/NetSlowCoreBoundaryReturn.lean)).
For every sufficiently late baseline the coordinate changes by more
than e at some scheduled offset. The elementary inequality
(u−v)²≤2((u−a)²+(v−a)²) gives a lower bound e²/2 for the sum of
squared deviations at baseline and all offsets. By continuity of the
finite sum this bound passes back to x along the returning integers
([spread](lean/NetSlowCoreBoundarySpread.lean)). Integrate and use
invariance to obtain the claim with δ=e²/(2(1+|T|)).
