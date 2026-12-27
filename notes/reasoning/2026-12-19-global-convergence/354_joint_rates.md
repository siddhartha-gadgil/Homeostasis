# 354. One relative stability tolerance for all fourteen inputs

**Theorem.** Let k,m,E,R be any positive kinetics, growth and totals
with steady profile s(1,2,5,B,600L−3,3,200L−1,1), for s>0,L≥1,B≥10.
There is a single c>1, independent of the reference, such that changing
each of the eleven rates, m, E and R independently by any factor in
[1/c,c] preserves global asymptotic stability. Attraction is uniform on
compact sets of nonnegative starts for each fixed choice of parameters.
See [Safe and uniform](lean/NetJointRateGlobal.lean).

This is stronger than openness at each parameter choice. The reference
family is noncompact in abundance ratio, complex occupancy and rates.
The result permits simultaneous uncertainty in turnover, binding and
catalysis. It does not give a numerical stability radius or imply that
all parameter choices belong to these neighborhoods.

**Sensitivity.** Put t=c¹⁴−1. When 0≤t≤1/1000 each of the eight new
positive equilibrium levels differs from its reference by at most 510t
in relative terms. See [sensitivity](lean/NetJointRateSensitivity.lean).
This is a conservative estimate, separate from the stability tolerance.

**Kinetic formulation.** Use zero-based Lean indices. From the actual
inputs set

    L=(3k₇−k₁₀)/(200m),   s=R/(800L),   B=E/s−12.

Require L≥1 and B≥10. Use the reference above and the actual values of
m,k₀,k₃,k₆,k₉,k₁₀ to reconstruct the remaining rates by the balances
in [343](343_profile.md). The reconstructed transfer catalysis equals
k₇ by the choice of L. It therefore suffices that k₁,k₂,k₄,k₅,k₈
are each within a factor c of the reconstructed values. See
[test and kinetic](lean/NetJointRateTest.lean). No equilibrium measurement
is needed. The existence proof leaves c unspecified.

## Projecting a perturbed equilibrium to the original rates

Let x denote the new equilibrium. Keep its a,r,y and use the original
rates in this sequence of balances

    H = k₈ay/(k₉+k₁₀+m)
    C = [my+(k₁₀+m)H]/k₇
    P = (k₆+k₇+m)C/(k₅r)
    T = [(k₇+m)C+mP]/k₄
    Z = (k₃+k₄+m)T/k₂.

Using the new rates instead would reproduce x. Products and quotients
multiply comparison factors, while positive sums take their maximum.
Thus H,C,P,T,Z are within factors c²,c⁴,c⁶,c⁸,c¹⁰ of their new
equilibrium values. With U=(k₀+m)a, D=mH, W=k₁Z, the remaining
balance W=U+D holds to within a factor c¹⁴. See
[trial_bound](lean/NetJointRateRatio.lean).

The reference has equal a and h, so k₈ times the reference free
OmpR-P level (200L−1)s equals k₉+k₁₀+m. Since y≤R'≤1.1R and
R=800Ls, we have H≤5a and D≤5U. Thus |W−D−U|≤6tU and
d=U/(W−D) is positive and within a factor 1+12t of one
([reserve and correction](lean/NetJointRateReserve.lean)).
Multiply H,C,P,T,Z and y by d, keeping a,r unchanged. All six
[balances now hold exactly](lean/NetJointRateProject.lean), so this
is an equilibrium at the old rates and growth with its own totals.

Each corrected level is within a factor 1+14t of x. The corrected
totals are within relative error 16t of the original totals.
Applying [353](353_fixed_kinetics.md) bounds the corrected relative
changes by 480t and [returning to x](lean/NetJointRateSum.lean) gives
510t. Normalization as in 353 puts the reference distance at most
18100·17t. Choosing c sufficiently close to one, independently of the
original inputs, puts this inside the neighborhood in
[352](352_uniform_partition.md).
