# 345. Four positive states obstruct separate complex energies

The test in 344 allowed deviations independent of the free regulator
levels. Here the concentrations satisfy both mass constraints exactly.
The obstruction applies to one synthetic choice of rates, with no
claim that these rates or states occur in cells.

Take the equilibrium of [343](343_profile.md) at m=1, E=22, R=800,
with A=98, D=I=N=1 and O=999800 in the Lean rate notation. The
remaining rates follow from the equilibrium. Write X=a+h, Y=X+z,
U=Y+t, V=y+h, C=c−3 and H=h−1. Thus V at equilibrium is 200.

Suppose throughout the positive mass class we have

    g(V)V' + b(V)CC' + d(V)HH' + T(V)(CH)'
        + f₁(x)X' + f₂(x)Y' + f₃(x)U' ≤ 0.

Then either T(780)>0 or all four coefficients at 780 vanish.
The fᵢ can depend arbitrarily on the full state. In particular with
T=0 there is no strict decrease even at a state with V=780 and
V'=−580. This covers a differentiable output potential plus separate
constant-weight quadratic complex energies and an arbitrary smooth
potential of (X,Y,U). Variable weights inside a potential introduce
additional derivative terms and require separate analysis.

## Proof

At V=780 choose (a,h) successively equal to (1,1), (1/3,0.001),
(1.01,1) and (1,1.01). Complete the states by

    z=(99a+h)/50, t=5z/2, J=1000000/3, F=1000013/5,
    c=(Ft−(22−a−h−z−t))/J, p=22−a−h−z−t−c,
    r=20−c, y=780−h.

All concentrations are positive and X'=Y'=U'=0. The four weights
in massRow, approximately (48.23,1,18.27,44.90), are strictly
positive. Their weighted sums of V', CC' and HH' vanish exactly,
whereas the weighted sum of (CH)' is strictly negative. Hence T(780)
is nonnegative. If it vanishes, each of the four inequalities must
be an equality. The first, third and fourth rows then force g, b and d
to vanish at 780 in that order.

[Rates and exact states](lean/NetProfilePhysical.lean) and
[balance, sign constraint and flat witness](lean/NetProfileObstruction.lean)
are checked in Lean.

The four atoms satisfy a restricted list of stationary identities.
The mixed derivative itself rules out stationarity of this weighted
sample. It gives no trajectory counterexample. The sign constraint
suggests testing positive coupling of the two complexes or using
additional restrictions on recurrent states.
