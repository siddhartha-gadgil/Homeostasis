# Two endpoint tests from cumulative sensor coordinates

[relay_global](lean/NetSlowCoreAxisRelayGlobal.lean) gives a sufficient
condition for global asymptotic stability in the setting of [396](396_uniform_slow.md)
without its small transfer hypothesis. Write p*, y* for free EnvZ-P
and free OmpR-P at the positive equilibrium. Set

    L = 1+O(delayZ+delayT),    A₀ = axisCost(P),
    α = K(E+A₀ y*)/(N+O+m),    l(r) = I+m+b(p*+r).

Require α<1 and at both r=0 and r=R require

    α [O l(r)+J(brL+O)] < m l(r)+J(m+bp*).

Any upper bound on α can also be used. This compares amplification
through the removal complex with damping by growth and depletion of
free regulator through transfer. The test does not require R/E small.
For example, with unit rates and m=1, E=R sufficiently small works
by y*≤R and continuity of the two margins at E=R=p*=0. The constants
are conservative. This does not prove the full small sensor statement
of [125](125_uniform_axes.md), especially for vanishing dilution.

## Proof

Use deviations from equilibrium on a compact invariant core.
Write U=Δ(y+h), H=Δh, X=Δ(a+h), Z=Δ(a+z+t+h),
ℓ=CF/(D+F). Define three linear coordinates

    T=U−Z,    B₁=T+F Δt/(D+F),    A₁=B₁−ℓ X/B.

With s=∂+m, [direct differentiation](lean/NetSlowCoreAxisRelay.lean) gives

    sT=(D+F)(B₁−T)−OH,
    sB₁=B(A₁−B₁)+CD/(D+F)(T−B₁)+ℓ(U−B₁)−OH,
    sA₁=A(B₁−A₁)−(O+Aℓ/B)H.

At [absolute maxima](lean/NetSlowCoreAxisRelayPeak.lean) add the
inequalities with weights 1/F, 1/ℓ and B/(Aℓ), respectively. This gives
[‖T‖≤‖U‖+L‖H‖](lean/NetSlowCoreAxisRelayGain.lean).
The coefficient one is essential. Write D₁=−Δr. The totals give
Δp=T−D₁. Thus

    sD₁=br(T−D₁)−bp*D₁+I(U−D₁)−OH,
    sU=J(D₁−U)−OH.

At the U peak use the value of |D₁| there as a lower bound for
‖D₁‖. At its own peak use the [free regulator equation](lean/NetSlowCoreAxisRelayReturn.lean).
Eliminating ‖D₁‖ yields the [necessary inequality](lean/NetSlowCoreAxisRelayLoop.lean)

    [m l(r)+J(m+bp*)]‖U‖ ≤ [O l(r)+J(brL+O)]‖H‖

for some r in [0,R]. By [397](397_regulator_axis.md) the free
ADP-bound sensor deviation is at most A₀ max(‖U‖,‖H‖).
Expand Δ(ay)=a(U−H)+y*Δa. The [removal peak](lean/NetSlowCoreAxisRelayRemoval.lean)
gives ‖H‖≤α max(‖U‖,‖H‖). Since α<1 the maximum is ‖U‖.
The strict margin is affine in r, so both endpoint tests force
‖U‖=0. [All other deviations vanish](lean/NetSlowCoreAxisRelayCore.lean).

## A sensor-only criterion at positive growth

[relay_sensor](lean/NetSlowCoreAxisRelaySensor.lean) removes equilibrium
measurements entirely. For m>0 it suffices that

    K E (m+F A₀)(m+O+J L) < m²(N+O+m).

Indeed [steady phosphate supply](lean/NetSlowCoreAxisRelayDose.lean)
gives m y*≤FE. Therefore α≤m/(m+O+JL)<1. This upper bound times
O+JL is strictly less than m, which implies both endpoint inequalities
by separating the br term. This is uniform over all regulator totals,
transfer association and release rates. It loses uniformity as m
vanishes or J grows without bound.

## Uniformity over every transfer rate

Keeping the dilution term at the T peak gives the stronger
[damped estimate](lean/NetSlowCoreAxisRelayGain.lean)

    (1+m/F)‖T‖ ≤ ‖U‖+L‖H‖.

Thus if α<1, Oα<m and FLα≤m, we have ‖T‖≤‖U‖.
The br term now disappears from the right side of the loop estimate.
This [proves stability](lean/NetSlowCoreAxisRelayFree.lean) regardless
of regulator dosage and transfer kinetics whenever these three
inequalities hold. Taking m/(m+O+FL) as an upper bound for α yields
[relay_uniform](lean/NetSlowCoreAxisRelayUniform.lean) for m>0 under

    K E (m+F A₀)(m+O+F L) < m²(N+O+m).

Together with the previous test, either F or J can be used in the
last factor on the left. Thus at fixed positive growth the small
sensor result holds uniformly even as J tends to infinity. The
remaining issue for the full sensor axis is growth approaching zero.

More precisely, in the fixed exchange window, [relay_failure](lean/NetSlowCoreAxisRelayFailure.lean)
shows that any failure satisfies

    m²(N+O) ≤ K E relayLimit(P),
    relayLimit(P)=(M+P A₀)(M+P+P(1+P delayLimit(P))), M=P+4P².

Indeed rapid growth already gives global stability above M. For the
remaining positive growth rates use the last criterion with the
window bounds. At zero growth the inequality is automatic. This is
a necessary condition for failure, with no assertion of sharpness.
