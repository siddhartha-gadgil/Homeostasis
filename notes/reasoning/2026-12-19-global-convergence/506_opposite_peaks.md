# 506. Opposite extrema give all-transfer stability without sensor scarcity

**Theorem** ([turnover_supply](lean/NetSlowCoreBoundaryWindowLowInputTurnover.lean)).
For 0 < r ≤ 1 ≤ T there is q > 0 such that all positive
kinetics and totals with

    A/J, B/J, N/J, O/J in [r,T],    I/J ≤ T,
    E/R ≤ T,    r ≤ Y/R ≤ 1−r,    (D+F)/J ≥ r,
    Q/J ≤ q

give global asymptotic stability at every dilution m ≥ 0.
At m > 0 all nonnegative starts qualify. At m = 0 require the
specified totals and exclude the absorbing corner. The uniform
attraction statement concerns compact sets at fixed parameters.

Transfer association b can be arbitrarily fast or slow. The
EnvZ-to-OmpR ratio can range from arbitrarily small to above one.
This extends the all-transfer case of 505 to comparable abundances
when the target stays in the interior and exit from the ATP complex
is not arbitrarily slow relative to catalytic transfer. ATP capture
and occupancy have no upper bound. The theorem concerns the
kinetic model and supplies no fitted cutoff or uniform relaxation time.

**More generally** ([pair_supply](lean/NetSlowCoreBoundaryWindowLowInputPairSupply.lean)),
in the window of 505 the same conclusion holds for Q/J ≤ q
whenever any one of the following holds.

* Q/(bR) ≤ q.
* E/R ≤ q.
* Y/R ≥ r and min(C,F)/(D+F) ≤ q.

The simpler theorem follows after reducing q since
(min(C,F)/(D+F))² ≤ Q/(D+F).

## Proof of the new case

Normalize R and J to one. In view of 505 one can bound E below
and take b small. The lower bound on Y makes K small. Use the
corrected donor stock Z of 505 with j = J/(I+J) and drive G.
On a compact invariant core let M denote the maximum species
deviation from equilibrium. For η chosen small, the deviations
of c, h and (1−τ)t are bounded by ηM, and Z differs from p
by at most 6ηM on deviations ([estimates](lean/NetSlowCoreBoundaryWindowLowInputPair.lean)).
Let L = max|ΔZ|. Suppose L ≥ σM, with σ fixed before η. Choose
a peak x and sign s such that sΔZ(x) = L. The [donor equation](lean/NetSlowCoreBoundaryWindowLowInputFace.lean)
forces s(r*−r(x)) ≥ 100ηM and Gσ ≤ 2jbE.
Here r in the dynamics denotes unphosphorylated OmpR.

Two bounds on dilution are incompatible.

1. The [weighted balance](lean/NetSlowCoreBoundaryWindowLowInputMild.lean)
   either gives, for some w in [1/2,1],

       |w Δp−Δr| ≤ w(L+6ηM)+20ηM,

   contradicting the inequalities at x, or forces m > 0 and

       J b r* E ≤ 2m(E+R)(b r*+I+J+m).

2. Write λ = y*/Y in [0,1]. The [regulator functional](lean/NetSlowCoreBoundaryWindowLowInputRegulator.lean)

       V = λ(W+Z)+(1−λ)(r+(1−j)c+βh)

   differs from r by at most 10ηM on deviations. Maximize
   −sΔV at z. Then s(r(z)−r(x)) ≤ 20ηM and
   s(p(z)−p(x)) ≤ 12ηM. The removal term at z has favorable sign.
   The [two derivative identities](lean/NetSlowCoreBoundaryWindowLowInputPeakCost.lean)
   involve opposite transfer costs. Use

       p(z)r(z)−p(x)r(x) = p(z)(r(z)−r(x)) + r(x)(p(z)−p(x))

   to bound the signed difference by 20(E+R)ηM. It follows that
   [mσ² ≤ 52jb(E+R)η](lean/NetSlowCoreBoundaryWindowLowInputCeilingGrowth.lean).

The [contradiction](lean/NetSlowCoreBoundaryWindowLowInputExclude.lean)
uses 52η < σ² and 312η(E+R)² < σ²r*E. Hence donor deviations
are small, and the earlier sensor and free-regulator estimates give
[global stability](lean/NetSlowCoreBoundaryWindowLowInputRectangleGlobal.lean).
The [uniform choice](lean/NetSlowCoreBoundaryWindowLowInputBox.lean)
uses the lower bounds on E and r* only in this remaining case.
