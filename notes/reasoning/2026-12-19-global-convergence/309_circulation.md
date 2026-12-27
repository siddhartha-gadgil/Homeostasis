# Projected circulation and an exact global stability criterion

Fix arbitrary positive rates, growth and supplies. Let P be the compact
nonnegative set with the prescribed totals, f the eight-species vector
field, V=y+h the phosphorylated regulator pool and n=Jc−Oh the net
chemical delivery flux. Write g=n−mV, so V'=g. Use [308](308_net.md).

**Theorem.** Global asymptotic stability with compact-uniform attraction
on all nonnegative starts is equivalent to the following condition.
For every ε>0 there is a real C² function F on the ambient species space
such that

    g(x)² ≤ DF(x) f(x) + ε     for every x in P.

See [exact_test](lean/NetExact.lean). There is no bound on the derivatives
of F as ε decreases. The charge g² sees only the pooled phosphorylation
rate. F may depend on all species. The theorem reduces the unrestricted
positive-growth question to a family of approximate derivative
inequalities. It does not construct certificates at unknown parameters.

**Circulation.** There exist L,δ>0 depending only on the fixed model.
Every nonconverging solution satisfies, for every sufficiently late a
and all natural numbers j,

    ∫[a,a+jL] (n−mV) dV = ∫[a,a+jL] g² dt ≥ jδ.

Here the line integral means the time integral after pulling back along
the trajectory. In the (V,n) plane this is signed area relative to n=mV
with vertical closing segments and clockwise orientation positive.
Indeed both the vertical segments and the reference line contribute zero
to the displayed one-form. No simplicity of the projected path is needed.
The Lean theorem [circulation](lean/NetIntegral.lean) uses differences
of integrals from time zero.

**Proof.** By Flat.total_late_samples, a nonconverging trajectory
eventually has |V(a+t)−V(a)|>η at some t in a fixed finite set of
nonnegative offsets for every starting time a. Take L>0 bounding those
offsets. Integrating (g−b)²≥0 up to that offset, with
b=(V(a+t)−V(a))/L, gives energy at least η²/L in each full block.
See [spend](lean/NetArea.lean) and [blocks](lean/NetCirculation.lean).
Add consecutive blocks. Any upper bounded function of time whose
derivative dominates g²−δ/(2L) eventually would grow without bound.
See [obstruction](lean/NetStorage.lean). If stability fails, there is
a compact invariant set in P missing equilibria. Apply the bound to F
along a trajectory there, contradicting compactness. In this direction
differentiability suffices, even if the inequality is omitted at equilibria.
See [global_of_storage](lean/NetGlobal.lean).

Conversely use the Tau Ceti flow with a smooth cutoff from Variation.Model.
On P it agrees at all forward times with the physical trajectory φ.
For large T take F(x)=−∫[0,T] g(φ_t x)² dt with the cutoff flow in the
ambient space. This is C². Translation of the integral gives
DF f=g²−g(φ_T x)² on P, and the last term tends uniformly to zero by
compact-uniform attraction. See [window_rate](lean/NetWindow.lean)
and [lie](lean/NetWindowRate.lean). The eight modules are replayed at
the end of lean/check_chemical.sh --center.
