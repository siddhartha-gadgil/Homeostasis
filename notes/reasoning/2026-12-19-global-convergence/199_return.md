# 199. Global stability from rapid return to the ADP branch

Use the measured-pool assumptions of [198](198_occupancy.md), including
positive growth m. Here R is total regulator, I transfer dissociation,
r free unphosphorylated regulator, α=CF/(B(D+F)), d₀=m(fR+E)/E.
Suppose αE≤y*, d₀≤N and there exist r₀, v>0 and weights T,P,H with
T≥1 and P≥H≥1 satisfying

    α(A+m)E ≤ m(R−r₀),      2α(A+m)E ≤ (11R/150−E)(m+v),
    v + C(T−1) ≤ B,         vT ≤ D(T−1)+F(T−P),
    vP ≤ b r₀(P−H),         vH+I(P−H) ≤ J(H−1).

Then there is global asymptotic stability at all nonnegative starts
and uniform attraction on compact sets. See
[EnvZResidenceGlobal](../../../LeanTheory/Design/EnvZResidenceGlobal.lean),
return_global. No direct comparison of OmpR-P association k or catalytic
removal O is needed. Both affect the equilibrium phosphorylation fraction.

## Two extrema on compact cores

[EnvZResidence](../../../LeanTheory/Design/EnvZResidence.lean) proves
free_floor and outside. Write X=a+h and Y=E−X. The observable

    U = Ft/(D+F) + p+c+y+h − αX

satisfies U'+mU=αAa−Oh. Thus mU≤αAE at a maximum on a complete
compact core. Since U≥R−r−αE, we have r≥r₀ everywhere. At a maximum
of V=z+Tt+Pp+Hc, each of the last four inequalities bounds one
coefficient of V'+mV. Therefore

    V'+(m+v)V ≤ mE+Aa ≤ (m+A)E,
    (m+v)Y ≤ (m+A)E.

These are bounds on complete paths in the limiting set. They need not
hold initially. In particular the supply bound addresses temporary
depletion of free OmpR on recurrent trajectories.

## Centering at the ADP end

The equilibrium itself gives a singleton core. For every core, including
this one, 2 l.a Y ≤ 11R/150−E. The potential exists since αE≤y*,
and λ≤d₀≤N implies (O+λ)/K≤1. With width W=11R/150 we get

    l.a E−W ≤ l.a X−E ≤ L ≤ l.a E.

The proof of pool_core_width now accepts any common interval of length
W. For integral bounds in width_norms center L at l.a−1/2 and M at
l.a. Deviations of their coefficients from these centers are at most
1/2 and 1 on a,h. On z,t,p,c add l.a to both allowances. This costs
l.a Y* times the relative norm bound, which fits the same width W.
Apply gain_core_width and global_of_attractor.

## Simple version and strict extension

[EnvZResidenceExample](../../../LeanTheory/Design/EnvZResidenceExample.lean)
proves rapid_return_global. It suffices that

    α≤5,     α(A+m)≤10m,   d₀≤N,    B≥16m+0.3C,
    F≥208m,  bR≥288m,      J≥176m+I.

Take r₀=2R/3, v=16m and weights 1,1.3,1.2,1.1. Thus when the
phosphate supply is limited and sensor cycling back to ADP is fast
relative to growth, even appreciable ATP competition is allowed.

At E=m=1, R=30 and f=1/5, take

    (A,B,C,D,F,b,I,J,k,N,O)=(3,1464,2804,1,2802,1120800/9599,1,2800,2100/5251,10,10),
    (a,z,t,p,r,c,y,h)=(89/100,1/400,1/400,1/400,9599/400,1/400,59/10,1/10).

return_balances and return_strict check the equilibrium, global
stability and failure of all five previous measured-pool tests.
99% of the sensor is on the ADP side at equilibrium. The example
establishes mathematical coverage without physiological calibration.
