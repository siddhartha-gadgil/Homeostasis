# 471. Global stability despite expansion of a tangent plane

**Theorem** ([expanding_global and instance_global](lean/NetSlowCoreBoundaryWindowExample.lean)).
For the rates (1,20,1,1,1,1,1,20,1,1,20) of [470](470_area_obstruction.md)
take any 23 ≤ E ≤ 24, 24 ≤ R ≤ 25 and any m ≥ 0. The positive equilibrium
is globally asymptotically stable, with compact uniform attraction at
fixed parameters. For positive dilution take all nonnegative starts.
At zero dilution take the given totals and exclude the absorbing corner.
The exact totals of the expanding example are in these intervals.

Thus at comparable protein abundances one can have transient expansion
and global convergence in the very same system. The high EnvZ-P
concentration in 470 cannot recur. The proof below bounds it by 4 on
every candidate recurrent set. The rates are a mathematical example
with fast ADP binding, catalytic transfer and catalytic removal. No
experimental calibration is assumed.

## A tunable estimate for the donor

Write A,B,C,D,F,b,I,J,K,N,O for the rates in order and a,z,t,p,r,c,y,h
for the species. Use α = CF/[B(D+F)], β = O/(N+O), τ = D/(D+F),
Y = αA/(Kβ). Choose 0 < d ≤ β, dL ≥ βY. On a compact invariant core
excluding the zero-growth absorbing corner, consider

    Wd = (1+α)a + z + τt + c + (1+α+d)h + r.
    Wd' = Ka(dy−βY) + (β−d)(N+O)h + m(E+R−Wd).

At a minimum below R−L we must have y > L by conservation. The
derivative would be positive, using a > 0 at zero growth. Thus
[Wd ≥ R−L](lean/NetSlowCoreBoundaryWindowStock.lean), giving

    r ≥ R−L−(1+α+d)E + p + (1−τ)t.

**Donor bound** ([donor_bound](lean/NetSlowCoreBoundaryWindowDonor.lean)).
For P > 0 assume

    F ≤ bP(1−τ),    IR ≤ (I+J)[R−L−(1+α+d)E+P].

Then p ≤ P on the core. Indeed at its maximum p satisfies bpr ≤ Ft+Ic,
while (I+J) max c ≤ bR max p. Substituting the lower bound for r rules
out max p > P. Reducing d makes the sensor contribution smaller at the
expense of increasing L. This flexibility matters near equal totals.

## Six scalar tests for arbitrary positive rates

**Theorem** ([six_tests](lean/NetSlowCoreBoundaryWindowTest.lean)).
Use the preceding hypotheses and require R > Y at zero growth. Let
stars denote the positive equilibrium. Set g = br*, j = bP, q = Ka*,
l = KR. Choose six strictly positive weights V,X,G,U,Z,T with
V ≤ G and U ≤ G+Z. Global asymptotic stability follows if all six
expressions are negative.

    I(X−V) + j(G−V) − (g+m)V + FT
    J(V−X) − mX + FT
    O(U−G) − mG + FT
    q(X−U) + (N+l)(G−U) + lZ − mU + FT
    B(X−Z+T) + A(U+G−Z) − mZ
    C(X+Z−T) − (D+F+m)T

Use the [coordinates](lean/NetSlowCoreBoundaryWindowPeak.lean)

    Δ(−p, −p−c, r−p, r−p+h, a+h, t)

relative to equilibrium. They separate points on a fixed protein class.
At the largest absolute deviation divided by the corresponding weight,
the signed derivative vanishes on a complete trajectory. Expand
Δ(pr) = r*Δp + pΔr and Δ(ay) = a*Δy + yΔa. In the
[exact rows](lean/NetSlowCoreBoundaryWindowRows.lean), bound each
off-diagonal contribution by its absolute value times the corresponding
weight and the largest normalized deviation. The two weight comparisons
allow p and y to be replaced by P and R. The six tests then force every
deviation to vanish. The [more general criterion](lean/NetSlowCoreBoundaryWindowCriterion.lean)
permits a different exact splitting of the two products for each row
and each state.

## Explicit certificate

Take d = 1/40, L = 1, P = 4 and weights (34,37,200,197,104,48).
The [equilibrium balances](lean/NetSlowCoreBoundaryWindowReference.lean)
give r* ≥ 22 and a*+m ≥ 18. Indeed 20z* = a*+m(a*+h*),
20t* ≤ a*+h*, and 20h*,20c* ≤ t* ≤ 6/5. The output equation
gives y* ≤ 1 and regulator conservation gives the reserve of free r*.
The p equation now implies p* ≤ 1. If a*+m < 18 then a*+h* ≤ 20,
so z* ≤ a*/20 + m. Sensor conservation would give E < 23.
Substitution verifies all six strict inequalities for every m ≥ 0.
