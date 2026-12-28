# 455. A transverse obstruction on the basin boundary

[Lean statement](lean/NetSlowCoreBoundaryRimWitness.lean), theorem
`Rim.noncontracting`. This proves the orbit part of [36](36_transverse.md)
directly, including zero growth in the supercritical regime.

Assume the hypotheses of `Failure`, with positive kinetics and totals.
At positive growth allow arbitrary nonnegative initial data. At zero
growth prescribe both totals and exclude the absorbing corner.
If an admissible solution fails to converge to the positive equilibrium,
there is a compact minimal invariant set on its basin boundary without
rest points. On it there is a complete solution y and a solution w of
the original variational equation w' = DF(y)w with zero changes to both
protein totals, unit initial sup norm, and
$$
  \|w(t)-c F(y(t))\|_\infty\ge 1
  \qquad(t\ge0,\ c\in\mathbb R).
$$
The quotient norm starts at exactly one by taking c = 0. This excludes
decay even after a time adjustment. It allows zero growth of the
perturbation and does not imply monotonicity between arbitrary times.

## Proof

Connectedness of the admissible class gives a point of the basin boundary.
Pass to a minimal invariant subset S of its limit set. At zero growth
the stock estimate keeps the absorbing corner out. See
[RimCore](lean/NetSlowCoreBoundaryRimCore.lean).

Choose basin points approaching S. Each future orbit eventually stays
away from S since its limit is the equilibrium outside S. Rebase at a
minimum of its distance to S, attained on a compact time interval.
Write the resulting points as x_n + d_n v_n with x_n nearest in S,
d_n positive tending to zero and v_n unit tangent to the prescribed
totals. Pass to a common subsequence with (x_n,v_n) tending to (x,v).

For any fixed nonnegative t and real c the point at time t+c d_n
on the complete orbit from x_n belongs to S. Therefore
$$
 d_n\le\|\phi_t(x_n+d_n v_n)-\phi_{t+c d_n}(x_n)\|_\infty.
$$
Divide by d_n and use strict differentiability in time and state.
The subsequence was chosen before t and c, giving the same direction
for every comparison. See [escape](lean/NetSlowCoreBoundaryRimEscape.lean).
The derivative flow solves the physical variational equation and its
two total variations solve the homogeneous dilution equation, hence
stay zero by [push_total](lean/NetSlowCoreBoundaryRimVariation.lean).

It now suffices to prove eventual strict decrease from the initial
quotient norm for every such direction on every candidate minimal set.
The invariant probability formulation and exclusion of this obstruction
remain separate tasks.
