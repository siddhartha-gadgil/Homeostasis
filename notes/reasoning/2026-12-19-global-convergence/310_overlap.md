# Opposite fluxes at one pooled concentration

Use the positive-growth setting of [309](309_circulation.md), with
fixed-total compact set P, velocity f, pooled concentration V=y+h,
net delivery n=Jc−Oh and g=n−mV. Call a probability μ on P stationary
here if ∫ DF f dμ=0 for every real C¹ function F on the ambient species
space. This is a condition on a single measure for all test functions.

**Theorem.** The following are equivalent.

1. Global asymptotic stability with compact-uniform attraction fails.
2. Some stationary μ has ∫g² dμ>0.
3. Some stationary μ has two support points x,y with
   V(x)=V(y) and g(x)<0<g(y).
4. Some stationary μ has a strictly positive lower bound for
   ∫(n−b(V))² dμ over all continuous real functions b.

Thus a failure would require the same pooled phosphorylation level
with net chemical delivery on both sides of the dilution demand.
Two points from a transient, or a finite list of moments, do not
supply the required stationary probability. No such counterexample
has been constructed.

## Separation

The exact test of 309 is unchanged with C¹ functions. For δ≥0,
[dual](lean/NetProbability.lean) shows that a stationary probability
with ∫g² dμ=δ exists precisely if every C¹ function F admits a point
in P where DF f+δ≤g². Necessity follows by integration and compactness.
For sufficiency consider the subspace of continuous functions on P

    DF f + a(g²−δ),       a real.

Every member has a zero. For a=0 take equilibrium. Otherwise apply
the hypothesis to −F/a. The function g²−δ−D(−F/a)f has a nonnegative
value and is nonpositive at equilibrium. P is connected by convexity,
so [intermediate value](lean/NetDual.lean) applies. Separate this subspace
from strictly positive functions using [probability](lean/VariationSeparate.lean).
The resulting positive normalized functional gives the required
measure by Riesz representation. Taking δ>0 yields
[failure](lean/NetFailure.lean) by 309.

## Observable consequences

A primitive of any continuous b composed with V is an admissible test,
so ∫b(V)g dμ=0 by [orthogonal](lean/NetRegression.lean). Thus

    ∫(n−b(V))² dμ = ∫g² dμ + ∫(mV−b(V))² dμ.

Taking b(v)=mv gives the optimal error. See [unexplained](lean/NetError.lean).

Continuity gives positive second moment exactly when g is nonzero
somewhere on the support, equivalently ∫|g| dμ>0. For any positive
a with 2a<∫|g| dμ, project the two compact support subsets g≤−a
and g≥a to the V axis. If disjoint, Urysohn separation gives a
continuous b valued in [−1,1] equal to −1 and +1 respectively on
the projections. Then |g|≤b(V)g+2a on the support, a contradiction
after integration. This proves [opposite](lean/NetFibre.lean) and
[overlap](lean/NetOverlap.lean). The seven modules are included in
lean/check_chemical.sh --center.
