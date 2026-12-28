# A differential sign estimate for all bounded binding limits

For the normalized paths of [422](422_finite_motion.md), let a,y,h
be the deviations in ADP-bound sensor, free OmpR-P and removal
complex. Put η=1/(N+O+m). The [signed limit theorem](lean/NetSlowCoreAbundantFiniteSign.lean)
gives a continuous function W on the compact trajectory closure with

    (a+ηa')y' ≤ W'.

No kinetic comparison or lower bound on either transfer time is needed.
Thus on long intervals the average of the left side is bounded above
by the oscillation of W divided by interval length. This controls a
correlation of the output with sensor availability and its rate of
change. It does not require free OmpR-P to be monotone.

## Transfer network

Choose U≥V≥0 with U+V=ℓ and UV=ℓτ. With H the donor pool,
the [two stages](lean/NetSlowCoreAbundantFiniteStages.lean) satisfy

    H=Ui+Vj,   Ui'=Ft−(1+mU)i,   Vj'=i−(1+mV)j.

For ℓ>0 use i=(H−Vj)/U. At ℓ=0 use i=j=Ft. Here t denotes
ATP-bound sensor. The remaining filter states z,t obey

    z'=Aa−(B+C+m)z+Dt+j,    t'=Cz−(D+F+m)t.

Use [positive steady gains](lean/NetSlowCoreAbundantFiniteWeights.lean)
Z,T,I,J for z,t,i,j at constant unit input a, without synthesis.
Write R=(a,z/Z,t/T,i/I,j/J). For a common offset b and scale σ
let u=b+σR. The normalized deviations have already removed the
constant synthesis input. The [balances](lean/NetSlowCoreAbundantFiniteRouting.lean)
are precisely those of [424](424_balanced_transport.md), with
port 0, supply σ times −(a+h)' and capacities (0,Z,T,UI,VJ).
In particular zero capacity simply gives an algebraic balance.

When σ=ρ and b is the limiting scaled ADP-bound equilibrium amount,
the input is bounded below by [423](423_finite_entropy.md).
All readings inherit this bound. At a joint minimum over the closure
and all vertices, the derivative of capacity times the reading
vanishes along a complete translate. Positive upstream weights
[propagate the minimum](lean/NetSlowCoreAbundantFinitePropagate.lean)
back to the input.

## Two amplitude regimes

For ρ>0 subtract the network cost of 424 from S of 423. The supply
terms cancel in the inequality. Subtract ηbρy and divide by ηρ²
to get [W](lean/NetSlowCoreAbundantFinitePhase.lean).

For ρ=0 use R itself and [quadratic network storage](lean/NetSlowCoreAbundantFinitePair.lean)
Q=Σ cᵢ(Rᵢ²+η²Rᵢ'²)/2. With d=−(a+h)' we have Q'≤ad+η²a'd'.
Write y₀ for the scaled equilibrium output. The linearized binding
equation is h'=y₀a+by−h/η. Differentiation now gives the
[same estimate](lean/NetSlowCoreAbundantFiniteTangent.lean) with

    W = (ηah'−(1+ηy₀)a²/2−η²a'²/2−Q)/(ηb).

The opposite sign with strict dissipation remains to be formalized.
