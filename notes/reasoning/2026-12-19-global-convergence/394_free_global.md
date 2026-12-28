# A criterion using total EnvZ and transfer association

[free_global](lean/NetSlowCoreThinFreeGlobal.lean) strengthens
[393](393_cone_global.md). For sufficiently small η in the same window
and at any positive growth rate, either of the following suffices for
global asymptotic stability:

    I+J ≥ 2 exitSlope(P) η,      bE ≥ captureSlope(P) η.

Here E is total EnvZ. The second inequality uses only the transfer
association constant and sensor dosage on its left. It does not
require a measurement of the free reactants. In particular, arbitrarily
long residence in the transfer complex is compatible with this theorem.
All constants depend on P and can be large.

## From dosage to free reactants

Suppose the first test fails but the second holds. Since
captureSlope(P)≥2 exitSlope(P), b(E+R)≥I+J and η=J. Suppose global
stability fails. By [392](392_linear_failure.md), m≤driftCost(2P)η
and y≤2Y throughout each compact invariant core for small enough η.
Write h₀=m+J and q=1+exitSlope(P).

At maxima of the four cumulative sensor coordinates, the same delay
inequalities as [389](389_closed_uniform.md) apply to concentrations
with input mE+Jc≤h₀E, and the removal row uses Ky≤2P⁴(N+O).
Hence [Z≤C h₀E](lean/NetSlowCoreThinFreePeak.lean), where
C=(2P⁴+1)spanCost(P). Choose η small enough that 32qC h₀≤1.

The second test gives bE≥64q²h₀. Apply the
[weighted free-reactant minimum](lean/NetSlowCoreFloor.lean) via
[free_floor](lean/NetSlowCorePool.lean) with lower bound 64q²h₀
and D=1/(16q h₀). The size condition 4(64q²h₀)D²h₀=1
is exact. The [result](lean/NetSlowCoreThinFreeMin.lean) is
b(p+r)≥2q h₀ everywhere on every core. Now 393 applies.

Thus every remaining failure has I+J, m and bE all O(η).
The regulator-side scale bR may still be large.
