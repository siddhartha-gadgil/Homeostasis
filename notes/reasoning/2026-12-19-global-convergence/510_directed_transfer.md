# 510. A linear growth threshold for slow effective transfer

[Theorem directed_global](lean/NetSlowCoreBoundaryWindowLowInputDirectedGlobal.lean).
For positive rates, totals and growth m write

    η = min(J,b(E+R)J/(I+J)),    Qₘ = CF/(D+F+m),
    S = m+(F+m)C/(D+F+m).

Suppose 8η ≤ m. Either of the following suffices for global
asymptotic stability from every nonnegative start, with uniform
attraction on compact sets at fixed parameters.

    η[9mB+S(8A+9m)] ≤ m B(O+m),      or
    Qₘ(8A+9m) ≤ B(O+m).

There is no condition on the removal association K or dissociation N,
or on the position of the closed set point. Replacing η by J gives
tests independent of both protein totals and both binding rates.
For example if Q = CF/(D+F) satisfies 8AQ ≤ BO and 9Q ≤ B,
the second test works as soon as m ≥ 8η. Thus the growth requirement
can be far below the phosphorylation rate when successful transfer is
slow. The result supplies sufficient conditions within the model,
not evidence that a particular strain satisfies them.

[Linear threshold](lean/NetSlowCoreBoundaryWindowLowInputDirectedFloor.lean).
For any fixed positive A,B,C,D,F,O assume

    9η ≤ B,    2η[9B+8A+9C+8AC/(D+F)] ≤ BO.

It suffices that m ≥ max(8,16AQ/(BO))η. This follows from the
first test using S ≤ m+C and S ≤ m+Q+mC/(D+F). Compare the
square-root scale in the explicit growth estimate of 382. The
qualitative all-growth result 396 has an unspecified cutoff. Here
the bounds are explicit and allow parameters to vary together.

## Proof

Use the [six cumulative coordinates](lean/NetSlowCoreSixPeak.lean)
h, x=a+h, V=x+z, Z=V+t, U=y+h, y. Adjoin equilibrium to a compact
invariant core. Let M be the maximum absolute deviation over these
coordinates. The transfer flux deviation has magnitude at most ηM.
By [the first five rows](lean/NetSlowCoreSixInward.lean), if M>0
it must occur at y. Choose c in {−1,1} so at this point cΔy=−M.
Then cΔh≥0 since |ΔU|≤M.

Let d=ηM/(mE) and H=max cΔh. For the separate signed maxima
X,L,P of cΔx,cΔV,cΔZ the [peak inequalities](lean/NetSlowCoreBoundaryWindowLowInputSigned.lean) give

    mX + A(X−H) ≤ B(L−X),
    mL + C(L−X) ≤ D(P−L)+dmE,
    mP + F(P−L) ≤ dmE.

Subtract H plus d times each equilibrium coordinate. If the first
remainder is positive the inequalities force successively larger
remainders, contradicting the last row. Thus
[X ≤ H+d x*](lean/NetSlowCoreBoundaryWindowLowInputDirected.lean).

Each rate test gives 8h* ≤ a*. For the first use
(O+m)h* ≤ ηE, Bz*=(A+m)a*+mh* and mE ≤ mx*+Sz*
([reserve](lean/NetSlowCoreBoundaryWindowLowInputDirectedReserve.lean)).
For the second use the equilibrium gain in 509.
Write T=d x*. Since mU≤ηE throughout the core,
[4T ≤ a* and Ky*T ≤ Ka*M/8](lean/NetSlowCoreBoundaryWindowLowInputDirectedScale.lean).

At the signed h maximum, cΔa ≤ T, so
(N+O+m)H ≤ Ky*T+2Ka*M. At the y peak cΔa ≤ H+T.
If c=−1 then H≤h*, so a≥a*/2 there. For c=1 use y≤y*.
The [product estimates](lean/NetSlowCoreBoundaryWindowLowInputDirectedProduct.lean)
therefore give KcΔ(ay) ≤ Ky*(H+T)−Ka*M/2.
Since Ky* ≤ (N+O+m)/8, the [right side is nonpositive](lean/NetSlowCoreBoundaryWindowLowInputAdverse.lean).
The y balance now forces mM≤ηM. This contradiction
[collapses the core](lean/NetSlowCoreBoundaryWindowLowInputDirectedCollapse.lean).
