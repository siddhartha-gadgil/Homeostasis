# 194. A rate-independent comparison for relative inputs

[EnvZCutTent](../../../LeanTheory/Design/EnvZCutTent.lean) and
[EnvZTentSensor](../../../LeanTheory/Design/EnvZTentSensor.lean).
The idea is related to [continuous thermomajorization](https://pure.tudelft.nl/ws/portalfiles/portal/128389947/PhysRevA.106.012426.pdf).
Here a family of concave functions controls the motion of a sensor pool
with perturbed binding rates. No reversibility assumption is required.

Write w for the six positive equilibrium sensor concentrations, d for
the current sensor displacement, E for the sensor total and m>0.
Let z(S) denote the sum of entries in a subset S. On any compact
core assume the following two exposure bounds everywhere, in notation 04.

    |p(r−r*)| ≤ δ p* r*,    |a(y−y*)| ≤ δ a* y*.

For every state and every subset S the Lean theorem sensor_bound gives

    d(S) ≤ (2δ/E) F(w(S)),
    F(t) = Σ_T min((E−w(T)) t, w(T)(E−t)).

In particular |d(S)|≤32δE (uniform_bound), regardless of rate ratios.
The sum runs over the 64 subsets. Each summand is at most t(E−t).

## Argument

If the conclusion fails, choose c>2δ/E still giving a positive
maximum of d(S)−c F(w(S)) over states and cuts. The tent belonging to S
has a slope jump E at w(S), and the other summands are concave.
Removing a member or adding a nonmember at this maximum shows that for
some real α every inside relative displacement is ≥α+cE/2 and every
outside one is ≤α−cE/2. This is the general separation theorem.

Subtract 1+α times each equilibrium edge flux from the corresponding
current flux. Because the equilibrium is stationary, the derivative
of the cut mass is unchanged. Residual fluxes from members are positive
and those from nonmembers negative, including the two perturbed binding
edges by the exposure bounds. Dilution with synthesis acts as transitions
from each state to free EnvZ. At least one such transition crosses any
nonempty proper cut. Hence the derivative is strictly negative, impossible
at a maximum along a complete path.

## Next feedback step

Use the sharper bound with the singleton and complementary cut to
control each relative sensor displacement by 128δ. Combine with the
potential balance from 175 (EnvZPotential.lean) to bound the relative
free regulator displacements in terms of sensor oscillation. The
concentration caps are needed to absorb the nonlinear part of the two
exposures. This last step remains to be done. The estimate alone does
not assert convergence.
