# The mobile EnvZ refinement

[mobile_obstruction and mobile_global](lean/NetSlowCoreAxisStockGlobal.lean)
complete the mobile-pool assertion of [125](125_uniform_axes.md).
Use exactly the kinetic window and positive-equilibrium conventions of
[411](411_uniform_axes.md). Write Z=a+z+t+h for the EnvZ states outside
phosphorylated EnvZ and its transfer complex. There is ε>0 depending
only on the window such that if global asymptotic stability fails, then
on every admissible compact invariant core containing a point different
from equilibrium, after adjoining equilibrium,

    K max Z > ε(N+O).

Consequently a bound in the opposite direction on all nontrivial
admissible cores suffices for global asymptotic stability. The threshold
is existential. A small equilibrium value alone is insufficient evidence
for this test. This distinguishes total sensor abundance from the pool
available to the nucleotide exchange and removal reactions.

## Proof

On failure, effective transfer speed is at least s>0 by [396](396_uniform_slow.md)
and K min(E,R) ≥ a₀(N+O) by 411. Let Q=max Z on the enlarged core.
For any small tolerance t>0 one can require (2+18P/s)Q ≤ t min(E,R)
by taking KQ/(N+O) small enough. The [transfer](lean/NetSlowCoreAxisStockTransfer.lean)
and [output](lean/NetSlowCoreAxisStockOutput.lean) estimates give

    mE ≤ 2PQ,    c ≤ 3PQ/s,    (1−t)R ≤ y.

Indeed, most sensor is then phosphorylated and outside the transfer
complex, so fast effective transfer forces little free unphosphorylated
regulator. The [integrator estimate](lean/NetSlowCoreAxisStockHigh.lean)
also gives y ≤ (1+t)Y, and y* ≥ tY for t ≤ a₀/(2P⁴), t ≤ 1/2.

In the pair and interior tests the sensor dosage estimates only need
an upper bound on the ADP-bound state, together with a growth bound.
[Inflate Q](lean/NetSlowCoreAxisStockChoice.lean) by a fixed factor
to obtain both, using mE ≤ 2PQ and KE ≥ a₀(N+O).
[Split at y*=(1−t)Y](lean/NetSlowCoreAxisStockCore.lean).
Above or at this value, y ≥ (1−t)²Y everywhere, so the scalar
projection argument of 411 applies. Below it, equilibrium balance
forces positive growth and the interior deficit argument applies
with t ≤ y*/Y ≤ 1−t. Both give a singleton.
