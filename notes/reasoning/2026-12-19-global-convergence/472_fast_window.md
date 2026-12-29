# 472. A global stability region with independent kinetic inequalities

**Theorem** ([fast_global](lean/NetSlowCoreBoundaryWindowFastGlobal.lean),
[Regime](lean/NetSlowCoreBoundaryWindowFastRates.lean)).
Write A,B,C,D,F,b,I,J,K,N,O for the eleven positive rates in order.
Let E > 0, R ≥ E and suppose there is a rate q > 0 satisfying

    max(A,C,F,I) ≤ q,       2C ≤ D+F ≤ 3q,       N ≤ 40q,
    min(B,J,O,bE,KE) ≥ 20q.

For every m ≥ 0 the positive equilibrium is globally asymptotically
stable. All nonnegative starts qualify at positive growth. At zero
growth take the prescribed totals and exclude the absorbing corner.
The threshold condition is automatic. Attraction is uniform on compact
sets of admissible starts for each fixed parameter choice.

For the [expanding-plane rates](470_area_obstruction.md), take q = 1.
The theorem covers every R ≥ E ≥ 20, extending the rectangle of
[471](471_donor_window.md). All eleven rates can also vary independently
in an open region. No upper bounds on the two association rates,
catalytic transfer, catalytic removal or ADP binding are needed.

The comparisons put ADP capture and both catalytic exits on a faster
time scale than phosphate addition. The association comparisons use
total sensor as a concentration scale. They do not assume the free
reactants stay abundant along a trajectory. The result includes
regulator excess of any size, as well as equal protein totals. The
factors are sufficient mathematical bounds. No joint experimental
calibration or necessity of a twentyfold separation is asserted.

## A single comparison across dilution rates

Use the notation and six coordinates of 471. The rate assumptions give
α ≤ 1/40, β ≥ 1/3, and βY ≤ E/800. Take d = 1/40, L = E/20,
P = 3E/20. The donor bound applies since bP ≥ D+F and

    R−L−(1+α+d)E+P ≥ R/20 ≥ IR/(I+J).

The same reserve inequality gives y ≤ 11E/10 independently of R.
This is essential when free regulator greatly exceeds sensor. Use this
bound in the fourth comparison row in place of R.

Put θ = B/(B+m). The [equilibrium fluxes](lean/NetSlowCoreBoundaryWindowFastFlux.lean)
satisfy

    20t* ≤ a*+h*,    20c*, 20h* ≤ t*,    Ka*y* ≤ 3qt*.

Indeed Bz* = Aa*+m(a*+h*) and (D+F+m)t* = Cz*. The bounds on
C(A+m) and B give the first inequality. The remaining inequalities
follow by balancing the two catalytic fluxes against phosphate addition.
Consequently Ky* ≤ q/5 and y* ≤ E/100, so r* ≥ 19E/20.
Then br* ≥ 19q and bp*r* ≤ q(t*+c*) give p* ≤ E/100.
In particular a*+z* ≥ 9E/10. Using the z* identity again and
10(a*+h*) ≤ 11a* gives BE ≤ (5/4)(B+m)a*, or
[a* ≥ 4θE/5](lean/NetSlowCoreBoundaryWindowFastReserve.lean).

Use weights

    (15, 81/5, 100, 100−6θ/5, 49θ, 22).

The fifth weight accommodates depletion of the free ADP complex by
rapid growth. In the fourth row the difference of the third and
fourth weights also scales with θ. Specifically
22F−m(100−6θ/5) ≤ 22qθ. Thus that row is at most

    −82K(4θE/5) + (251/5)θK(11E/10) + (6/5)θ(40q) + 22qθ < 0.

See the [fourth-row estimate](lean/NetSlowCoreBoundaryWindowFastCost.lean)
and [remaining rows](lean/NetSlowCoreBoundaryWindowFastRows.lean).
The general weighted maximum criterion of 471 now gives the conclusion.
