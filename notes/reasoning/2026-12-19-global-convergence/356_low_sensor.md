# 356. A fixed undiluted circuit down to arbitrarily small sensor dosage

[Rate test](lean/NetLowSensorKinetic.lean). For arbitrary positive rates indexed from zero put

    Z=k₀/k₁, T=k₂Z/(k₃+k₄), C=k₄T/k₇, H=k₇C/k₁₀,
    K=(k₆+k₇)C/k₅, Y=(k₉+k₁₀)H/k₈.

There is a universal ε>0. Suppose Z,T,C,H are within ε of 2,5,3,1 respectively
and K≥40Y. Fix all eleven rates. For every pair of totals satisfying

    0 < E ≤ εK/4,    |R/Y−4| ≤ ε

the undiluted system has a positive equilibrium with free OmpR-P exactly Y,
globally asymptotically stable on its prescribed class except for the absorbing
state. Attraction is uniform over compact subsets of admissible starts for
each fixed pair. There is no claim of uniform relaxation as E goes to zero.

This is a range of independent total changes at fixed kinetics, extending
to arbitrarily low sensor abundance. The equilibrium set point follows from
classical robustness. The new conclusion is attraction throughout this range.
The upper sensor cutoff scales with K, which can be chosen arbitrarily large
before fixing the circuit. The result does not locate a measured strain within
this family since ε has no numerical lower bound here.

[Realization](lean/NetLowSensorGlobal.lean). Choose the six quantities above
independently within the indicated ranges and choose k₀,k₃,k₆,k₉,k₁₀
arbitrarily positive. [Solve](lean/NetLowSensor.lean) the six definitions for
the remaining rates. Direct substitution verifies the balances at

    (s,Zs,Ts,Ks/r,r,Cs,Y,Hs),   r=R−Y−(C+H)s.

[Existence](lean/NetLowSensorRoot.lean). Take ε≤1/200. On [0,εY] we have
0<r≤4Y, and ((1+Z+T+C+H)s−E)r+Ks goes from negative to nonnegative.
An interior or right endpoint root gives the prescribed totals.

[Normalization](lean/NetLowSensorShape.lean). With w=s/Y and u=R/Y take
L=1/(200w)≥1 and donor coefficient K/r≥10 in [355](355_closed_profile.md).
Use the reference

    (1,Z,T,10,200(u−1−Hw)−C,C,200(1+Hw)−H,H).

Its sup distance from the center is at most 601ε. Taking ε at most the
neighborhood radius divided by 602 finishes the argument.

All five modules replayed with warnings as errors and the six printed
axiom checks use only propext, Classical.choice and Quot.sound.
