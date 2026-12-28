# A nonzero limiting path with an exact graph

[escaping_limit](lean/NetSlowCoreAbundantEscape.lean) formalizes the
compactness step of [127](127_finite_abundance.md) for diverging
removal association on the sensor scale. Fix the bounds of
[415](415_projection.md). Allow an arbitrary additional predicate on
the parameters and failure data, for example the rate inequalities of
127. Suppose there are failures in this family at simultaneously
arbitrarily large R/E and KE.

There is a sequence of such failures with R/E≥n and KE>n. For each
one take the [complete path](lean/NetSlowCoreAbundantTrial.lean)
given by failure of the compact-core criterion, centered at the positive
equilibrium and normalized by the maximum absolute species deviation
over the core. Along a nontrivial filter finer than the tail filter,
the normalized paths converge pointwise on the whole real line to X.
Every coordinate is 10P-Lipschitz and bounded by one in absolute value.
Some coordinate has absolute value one at time zero. For a single
nondecreasing 1-Lipschitz function φ with φ(0)=0,

    d=X₀−X₆,   X₀=φ(d),   X₆=φ(d)−d.

The proof uses compactness in the product topology twice.
The [normalized path conditions](lean/NetSlowCoreAbundantCompact.lean)
are closed in the product of cubes, including the finite union of
conditions giving unit displacement. The [graph functions](lean/NetSlowCoreAbundantSlopes.lean)
form a closed subset of the product of intervals [−|s|,|s|].
The [Lipschitz estimate](lean/NetSlowCoreAbundantLimit.lean) permits
evaluation at the varying difference d. Graph errors at most 1/(n+1)
vanish along every finer filter.

This conclusion alone gives no differential equations for X. The
next step is to pass the pooled balances and the transfer equation
to the limit, retaining possible zero transfer times.
