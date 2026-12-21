# 188. Uniformity in transfer binding through the threshold

[EnvZCopyUniform](../../../LeanTheory/Design/EnvZCopyUniform.lean), theorem
`Copy.uniform_binding`. Fix all positive rates except b in the notation of 04.
There are positive ρ, δ, σ independent of b such that for **every** b>0,
0<E<ρ, R>0, R≥s−δ, 0≤m<σE (and R>s if m=0), the positive steady state
is globally asymptotically stable with the admissibility and compact
uniformity in 187. The association step may be arbitrarily fast even as
free acceptor becomes scarce. This removes the bE restriction of the first
test in 187 in this region. It does not quantify physiological coverage.
See also 70 for the earlier analytical approach.

## Proof

[EnvZCopyLift](../../../LeanTheory/Design/EnvZCopyLift.lean) uses a difference
d=x−y of states on one core. Set T=d₃+d₅, Z=T+(1−τ)d₂,
A₁=Z−α(d₀+d₇), H=A₁−βd₇, V=d₅, X=(0,Z,A₁,T,H,V),
D₀=d₆+d₇+H. Then D₀'=z₀−mD₀ where
z₀=−kβ((x₆−s)d₀+y₀d₆). Up to common translation and −mX,
the six rows follow the copying equations in
[EnvZCopyDiameter](../../../LeanTheory/Design/EnvZCopyDiameter.lean), definition
`flow`. In particular V receives b x₄(T−V)+b y₃(H−D₀−V)−IV.

Inspired by the [oscillation seminorm](https://www.cmap.polytechnique.fr/~gaubert/PAPERS/GaubertQuIEOTD14QuFinal.pdf),
normalize pair differences by widths 1 for pairs involving V and
1−q^(i+j) otherwise, using ranks (1,2,3,3,4) for i,j. Take q from
`Copy.fraction` and p=q⁸. At maximal normalized difference U and
|D₀|≤pU, the other rows have enough slack to absorb the shift D₀ in
the fast input. A step toward the root improves the bound because it
decreases rank. The active difference of flow entries is at most
2|z₀|−IpU (`contract`).

[EnvZCopyProjection](../../../LeanTheory/Design/EnvZCopyProjection.lean)
assumes |x₆−s|≤B₀ and (2p+1)C<Ip², with
C=kβ[B₀(1/α+1/β)+E(2+1/β)]. Then |z₀|≤CU in the indicated cone.
Maximizing (pU)²−D₀² over state pairs excludes a positive maximum by
differentiation. Consequently every row difference is Lipschitz in D₀.
At extrema of the scalar coordinate all row velocities therefore vanish
by `Cut.flat`. Uniqueness forces the extrema to coincide.

[EnvZCopyTrap](../../../LeanTheory/Design/EnvZCopyTrap.lean) proves the range
bound with B₀=(1+α+β)E at m=0 via extrema of W. For positive growth
use the explicit weights in `passage` at association floor ℓ.
The weighted sensor sum G satisfies 0≤G≤ME and
G'≤−E+Na+mEw.a whenever br≥ℓ and x₆≤s. Under `Passage.Test`,
if x₆<s−B₀ anywhere, at a maximum of W+εG one has r≥B₀/4 and
x₆≤s−B₀/2. The derivative there is strictly negative, impossible.
The upper bound follows from 187. Finally choose B₀ by `narrow`,
δ=B₀/4, ℓ=kB₀/4, ε=kβB₀/(2N), σ=ε/(B₀+s+εB₀w.a).
For b≥k use the tilted test, for b≤k use 187. The minimum of
the two sensor cutoffs and B₀ is positive and independent of b.
