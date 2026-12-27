# Bounding phosphorylated OmpR by the time required for delivery

Use 312 at positive growth. The rate constants C,F,D,J below denote
ATP capture, phosphorylation, ATP release and transfer catalysis.
Set

    b = 1/C,   a = (D+F)/(CF)+1/F,   T = a+1/J,
    L = T(y+h)+a(p+c)+bt.

The concentrations p,t denote free phosphorylated and ATP-bound EnvZ.
The exact inventory balance on the prescribed pool is

    L' = E−(ADP-bound EnvZ + h)−p−TOh−mL.

Indeed the coefficients of z,t,c before substitution of the EnvZ
total are bC, (a−b)F−bD and (T−a)J, all one. The nonlinear association
rates disappear. Thus mL ≤ E on the support of any stationary probability
from 310. In general a linear observable with strictly negative derivative
above a level cannot exceed that level on the support. Test stationarity
with the primitive of min(level−s,0) composed with the observable.
The derivative is nonnegative everywhere and strictly positive above the
level. See NetBarrier.barrier and NetCapacity.capacity. This bound allows
arbitrary transient excess from the initial mixture.

Consequently one may truncate the triangle of 312 by y ≤ B whenever
B > 0 and mTB ≥ E. For B < R the four tests are (0,0), (R,0), (0,B),
(R−B,B). Interpolate first on each sloping or vertical edge and then
at fixed y. NetJoint.joint_on uses only the support and NetTrapezoid.limited
gives the four tests. T is the cycle time of 208. A small EnvZ pool and
slow serial processing restrict even the highest sustained phosphorylation
levels relevant to this obstruction.

## Strict comparison

In 312 change p* to 0.26, E to 3.47, C to 135.46, F to 133.46 and
transfer association to 134.2/95.888. At the same 26.04% pooled
phosphorylation, B=160 and weights (310000,420,301) work. The full
triangle test fails for **every** triple of weights. Its origin forces
all three weights nonnegative by testing individual axes. Add 0.037
times the loss at (500,0) in direction (0.148,1,4.714,−1.575,0.541)
to that at (0,500) in direction (0.169,1,0.97,0.956,0.091).
The constant and all three coefficients are strictly negative.
See NetLimited, namespace Crossing.Net.Limited, for the exact Lean
checks of stability and infeasibility. As in 312 these are constructed
rates for testing the method.
