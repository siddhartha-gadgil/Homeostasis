# 185. A uniform dilution cutoff below and through threshold

[Lean source](../../../LeanTheory/Design/EnvZSubcritical.lean), Critical.extended_global.

Fix any positive E and kinetic vector. One δ>0 covers all 0<m<δ and
0<R<s+δ. Positive equilibrium, global convergence from all nonnegative starts,
uniform attraction over compact sets of starts at fixed parameters and
Lyapunov stability all hold. The undiluted supercritical part of 184
remains in the statement, with its original restrictions. In particular no
bound on E/R or on reaction rates relative to each other is needed.

To cover 0<R≤H<s use a linear weight L=W−εF. In precursor_bound take
q=2H/E and l=2/(k₅ E). This permits evaluation both on the physical class
and with coordinates 3 and 6 frozen at any p≥E/2 and y≤H. Then W/2≤L≤W
on nonnegative states and L'≤m(E+R)−εW. On any compact invariant set,
maximizing L gives εW≤2m(E+H) everywhere.

For displacement d=x−z maximize L(|d|) over pairs. A signed linear functional
touching at the maximizer also has zero derivative there. Evaluate the
absolute displacements with bulk coordinates replaced by x₃ and x₆. In the
six active rows the corresponding closed field bounds the signed secant
from above except for k₈ z₀ |d₆| and k₅ z₄ |d₃|, each on two rows.
Their total cost is at most

    [(2+2α+β) k₈ + 2 k₅ (1+1/τ)] W(z) W(|d|).

When x₃≥E/2 and the bracket times W(z) is below ε, the derivative is strictly
negative unless d=0. Gauge.isolate gives sufficient inequalities in terms of
the weights. Compactness arguments from 184 finish the proof. Taking H
inside the band of 184 covers all smaller totals with one dilution cutoff.

The result says that even severe regulator limitation does not introduce a
second long-term response or sustained oscillation in the slow-growth model.
The limit is near full phosphorylation and need not equal the ACR set point.

[Relative saturation](../../../LeanTheory/Design/EnvZFraction.lean) gives a
uniform quantitative consequence at 0<R≤H<s. For every positive dilution,
m/(J+m) ≤ (R−y−h)/R ≤ (R−y)/R ≤ C m. This two-sided statement for both
readouts remains informative as R tends to zero where an absolute error
estimate alone would lose its content.
