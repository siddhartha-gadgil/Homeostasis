# A differential supply inequality for balanced transport

Consider any finite network of positive readings uᵢ with derivatives
rᵢ and second derivatives bᵢ. Let the nonnegative weights wᵢⱼ have
equal row and column sums at each vertex. Put

    Lᵢ(u) = Σⱼ wᵢⱼ(uᵢ−uⱼ),
    F(a,r) = a log a−a+1+η²r²/(2a).

Suppose Lᵢ(u)+cᵢrᵢ is zero except at one vertex o where it equals D,
and the corresponding differentiated balances hold with D'. Then the
[storage inequality](lean/NetSlowCoreAbundantFiniteNetwork.lean) is

    (Σᵢ cᵢ F(uᵢ,rᵢ))' ≤ D log a + η²(D'−Dr/(2a))r/a

where a=uₒ and r=rₒ. In particular cₒ can vanish. This is the
supply term in [423](423_finite_entropy.md).

The [convexity gap](lean/NetSlowCoreAbundantFiniteConvex.lean)
between the directional derivative at (a,r) along (a−b,r−s)
and F(a,r)−F(b,s) equals

    b(a/b−1−log(a/b)) + η²b(r/a−s/b)²/2.

Weighting this inequality by wᵢⱼ and summing cancels the differences
of F by [balance](lean/NetSlowCoreAbundantFiniteTransport.lean).
The proof uses no invariant measure. Application to the pooled
EnvZ transfer equations still requires a positive realization with
the constant synthesis contribution removed.
