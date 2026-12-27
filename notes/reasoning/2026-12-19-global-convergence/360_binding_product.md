# 360. A single product of the two bimolecular binding rates at all growth rates

[Lean theorem](lean/NetJointStockGlobal.lean). Fix the nine positive
first-order rates A,B,C,D,F,U,J,N,O. There exists δ>0 such that

    (bE)(kR) < δ

implies global asymptotic stability and uniform attraction on compact sets
at fixed parameters. Here b=k₆, k=k₉ and R is total OmpR (I in the paper).
Allow arbitrary positive E,R,b,k and all m≥0. At m=0 require R>Y and use
the prescribed class without the absorbing state. At m>0 allow every
nonnegative start.

The two factors bound transfer binding per free acceptor and removal binding
per ADP-bound sensor. Either may diverge if the other decreases sufficiently.
This removes the separate ceiling in [359](359_rate_ranges.md) for fixed
first-order rates. There is no numerical value of δ here. The
[slow transfer result](123_uniform_slow.md) and the small pool theorems
already suggest the convergence statement. The gain is a direct Lean proof
including stability and an explicit intermediate test. The condition of
[210](210_capture.md) uses ADP association B in place of b and positive
dilution in its bound.

## Explicit intermediate test

Write P=bER. At fixed rates except b there is an explicit ε>0 such that

    b(E+R)<ε and kP<ε

suffice. [The threshold](lean/NetJointStockHigh.lean) is independent of b.
Here is the proof, using the two arguments of [358](358_all_growth_capture.md).

### Low synthesis

First assume kmE,kP≤1. Let D₀=a+z+t+c+h=E−p. Keeping D₀ instead of E
in the [minimum of the constrained integrator](lean/NetJointStock.lean)
gives y≤Y+L D₀ with L the earlier sensor weight bound (Cut.factor).

Choose f=1/O, d=1/A, g=(1+Bd)/C, t₀=(1+Dg)/F, V=t₀+g,
w=V+d, l=f+1/J. With weights (w,V,t₀,V+l,w+f) on (a,z,t,c,h)
add f y to that weighted sum S. The derivative of this new sum is

    VmE+(V+l)bpr−D₀−U(V+l)c−m(S+fy).

At the [maximum](lean/NetJointStockPeak.lean) we have D₀≤VmE+(V+l)P.
Consequently the free output throughout the core satisfies

    y ≤ H = Y+(w+f+l+fL)(2V+l)/(kf).

Now apply the original [357](357_weak_capture.md) stock argument with
this H bounding y but the actual R still bounding r. With primed weights
from 357 evaluated at H, w'₊=w'+f'+l', put

    ρ=min(1,Λ(H)/(1+w'₊(2V'+l')/w')).

Then bE,kP,kmE<ρ give bp+ka<Λ(H), so the cut projection
[collapses the core](lean/NetJointStockLow.lean).

### High synthesis

For kmE≥ρ we have m>0. Use f=O/(2N), D₁=(1+f)/f+2(1+f)/O.
The c maximum gives Jc≤P everywhere. At the [maximum of (1+f)y+h](lean/NetJointStockFlux.lean)

    fkay+(O/2)h ≤ (1+f)P.

At a minimum of a with ka≤1 it follows that kay≤D₁P. Indeed if z is the
preceding maximum point and x the minimum point, then y(x)≤y(z)+h(z).
Use a(x)≤a(z) on the y term and ka(x)≤1 on the h term. Thus

    q=min(1,J,Bρ/[(B+C+1)(A+1+D₁)])

satisfies [ka+m≥q](lean/NetJointStockMinimum.lean) if kP≤q.
Otherwise m<1, and taking minima of z (free sensor) and a yields

    BkmE ≤ (B+C+1)[(A+1)k min a+D₁ kP] < Bρ.

At equilibrium (ka*+m)y*≤(1+N/O)P. Apply the weighted absolute deviations
of 358 with its high supply weights f₀ and l₀. The choice

    ε=min(ρ,q/[l₀+(1+N/O)(2f₀+1)])

ensures ky*(2f₀+1)≤1 and l₀b(R+E)<q. This proves the
[intermediate test](lean/NetJointStockScale.lean).

## Eliminate the remaining separate conditions

[Scale](lean/NetJointStockUnits.lean) concentrations by k, setting k to
one and b to b/k. In those units bER is exactly the original (bE)(kR).
By [the axis results](lean/NetJointStockAxes.lean) there is r>0 independent
of b giving stability when min(E,R)<r. At zero growth choose r≤Y so
only the small sensor axis can occur above threshold. Otherwise
b(E+R)≤2bER/r. The [normalized cutoff](lean/NetJointStockNormalized.lean)
δ=min(ε,rε/2) now suffices. Compact uniform attraction in the scaled
problem collapses every scaled invariant core, giving stability also in
the original units.

Fourteen modules replayed with warnings as errors. Twenty printed axiom
checks used only propext, Classical.choice and Quot.sound.
