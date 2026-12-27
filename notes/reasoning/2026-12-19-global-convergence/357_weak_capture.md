# 357. Arbitrary sensor abundance under weak transfer association and slow synthesis

[Uniform theorem](lean/NetWeakCaptureUniform.lean). Fix R>0 and arbitrary
positive kinetics except for transfer association b (Lean index 5).
There is an explicit ρ>0 independent of b,E,m. For all b,E>0 and m≥0,

    bE < ρ,    mE < Rρ

suffice for global asymptotic stability of the positive equilibrium. At
zero dilution require R>Y and omit the absorbing corner on the prescribed
class. At positive growth all nonnegative starts are allowed. Attraction
is uniform on compact sets of admissible starts for fixed parameters.

At zero growth the allowed E grows as 1/b even at fixed R and unrestricted
remaining kinetics. At positive growth the second bound limits the absolute
sensor supply. The point is that abundant sensor can accumulate predominantly
as free EnvZ-P, reducing feedback through the removal reaction. Compare
[191](191_uniform_sensor.md) which permits arbitrary association, growth and
regulator total at sufficiently low E. [356](356_low_sensor.md) has a
different uniformity over five unrestricted rates in a profile family.
The explicit bound here can be very conservative.

## Proof and constants

Use paper notation A,B,C,D,F,b,U,J,k,N,O for rates in order. Set

    f=1/(N+O), d=(1+kRf)/A, g=(1+Bd)/C, t=(1+Dg)/F, l=1/J,
    w=t+g+d, W=w+f+l, V=t+g.

On a compact invariant core use the [weighted sum](lean/NetWeakCapture.lean)
of sensor states (a,z,T,p,c,h) with weights (w,V,t,0,V+l,w+f).
Its derivative equals

    VmE + (V+l)bpr − (a+z+T+c+h) − kfa(R−y) − U(V+l)c − m stock.

At its maximum the derivative vanishes on a complete path. Since p≤E and
r,y≤R, [comparison](lean/NetWeakCaptureBound.lean) gives at every point

    wa ≤ W [VmE + (V+l)bER].

Thus [the cut projection](lean/NetWeakCaptureTest.lean) applies if

    bE + kW [VmE + (V+l)bER]/w < Λ(R),

using the constants of the scarce sensor theorem with H=R, since y≤R
directly. This is sufficient for the projection even if the earlier
sufficient test on H fails. The [positive radius](lean/NetWeakCaptureGlobal.lean)

    ρ = Λ(R) / [1+kW(2V+l)R/w]

ensures this strict inequality. Lean verifies invariance of ρ under any
change of b. Five modules replayed with warnings as errors and eight
printed axiom checks passed with propext, Classical.choice and Quot.sound.
