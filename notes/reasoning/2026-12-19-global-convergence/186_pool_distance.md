# 186. Two pool distances and an all-growth theorem

[Lean source](../../../LeanTheory/Design/EnvZPoolDistance.lean) in namespace Critical.

Take the absolute displacement from equilibrium in each of the two conserved
lists. The two complexes are counted in each list. Each displaced entry is
bounded by half the corresponding list sum since the signed sum vanishes.
At separate maxima on any compact core, differentiate a supporting linear
functional. Transitions within the list cannot increase the distance.
The product rule leaves the opposite pool as an input at just two edges.

    m Umax ≤ P Vmax,    m Vmax ≤ Q Umax
    P = b p* + k a*,    Q = b r* + k y*.

Thus PQ < m² suffices as in 04, now with a full Lean proof. In addition,
steady fluxes imply m p* ≤ F t*, (m+A)a* ≤ B z* and m y* ≤ J c*.
Consequently P < E max(b F/(m+F), k B/(m+A+B)) and
Q < R max(b, k J/(m+J)). If the product of these upper bounds is at
most m², cap_global proves global asymptotic stability. This improves
the earlier geometric mean test without needing equilibrium measurements.

Combining that test with 185 gives scarce_global. For fixed positive rates
and E there exists ρ>0 covering 0<R≤ρ at every positive dilution rate.
There is overlap with the earlier analytical small-regulator result in
71, which has additional parameter uniformity. This argument gives a direct
alternative proof in Lean with stability and uniform attraction over compact
sets of starts, plus a separate quantitative test beyond the scarce regime.
