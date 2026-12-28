# Global stability at bounded throughput, including arbitrarily small flux

[bounded_throughput](lean/NetSlowCoreFlowWindow.lean) fixes the seven
rates A,B,C,D,F,N,O and any M>0. One positive cutoff on effective
transfer speed η suffices for all totals and all positive b,I,J,K
provided a steady reference in the class satisfies

    K m E ≤ M,     0 < K J c* ≤ M.

The closed case assumes R>Y and excludes the absorbing state.
This removes the prescribed positive lower bound from [376](376_uniform_throughput.md).
The cutoff does not deteriorate as the flux goes to zero. The zero-flux
boundary equilibrium itself is not an eligible reference.

## Proof

For m above min(1,BO/(2C)), the scaled sensor total is bounded by
M/min(1,BO/(2C)), so the earlier smaller-pool theorem applies.
Otherwise [scaled_stock](lean/NetSlowCoreStockScale.lean) supplies
a bound L on K T* independent of the actual positive flux for η≤1.

Let P be the original capacity min(J min(E,R),bERJ/(I+J)).
[capacity_compare](lean/NetSlowCoreStockCompare.lean) gives

    P ≤ 4 (J c* + m E) + 2 η T*.

Indeed if min(E,R) ≤ 2(c*+T*), use P ≤ η min(E,R).
Otherwise the free reactants are at least half their respective totals.
Use the equilibrium complex balance and m c* ≤ m E.

If K J c* and η are both at most q, every core has K J c ≤ (1+L)q
by the flux comparison of 376. The high-synthesis contraction argument
[actual_scale](lean/NetSlowCoreLinear.lean) now takes any such upper bound
on core flux. For sufficiently small q a failure would force K m E ≤ B₀ q
with B₀ depending only on L and the seven rates. The capacity comparison
then forces K P ≤ [4(1+B₀)+2L]q. Taking q small enough contradicts
[flux_global](lean/NetSlowCoreFluxGlobal.lean). This proves
[tiny_flow](lean/NetSlowCoreTinyFlow.lean). For K J c* ≥ q apply 376.

Consequently any failures along η tending to zero with the seven rates
fixed and positive references must escape every bounded range of
K(m E + J c*). The large-supply argument of 78 is still to be formalized.
