# 362. Free acceptor can replace the transfer exit bound

Use [361](361_slow_certificate.md) for notation and constants. Write
d = R − E − Y. Fix G,M>0 and compact positive ranges for A,B,C,D,F,N,O.

[Theorem](lean/NetSlowCoreExcess.lean). There is a common δ>0 such that

    b d ≥ G,     k d ≥ G,     k E ≤ M,     J < δ

imply global asymptotic stability with uniform attraction on compact sets
at fixed parameters, for every m≥0. The initial states are as in 361.
The inequality d>0 implies the closed threshold condition. All rates are
positive, but U and J can simultaneously tend to zero. In the more general
version (excess), replace the last two tests by η<σ and kP<σ.

Thus at fixed pools and rates other than J,U with R>E+Y, sufficiently
slow catalytic transfer suffices uniformly in dissociation. The condition
leaves enough OmpR to cover the set point and even a full sensor pool
of complexes. The proof only needs free OmpR on the invariant set in
the low synthesis case. It says nothing about initially free OmpR or
about how quickly a nearly trapped complex turns over.

## Proof

The [explicit alternative](lean/NetSlowCoreGlobal.lean) to U+J≥L is

    b (R−E−Y−(H−Y)ρ) ≥ L,

where H and ρ are from 361. Indeed the first weighted balance at
kmE,kP≤ρ gives [y≤Y+(H−Y)ρ](lean/NetSlowCoreCeiling.lean).
Since c+h≤E this leaves br≥L. If U+J<L, then b(R+E)≥L>U+J,
so η=J and the projection weight s=λ/2. On the complex branch
max(‖ΔX‖₁,|Δu|)≤|Δc|/2. Thus half the binding damping
b(r₁+p₂) survives the forcing, leaving at least L/2 in the
[signed derivative](lean/NetSlowCoreComplex.lean). All other
estimates, including the high supply case, are unchanged.

For uniformity take H₀>0 bounding kH on the seven-rate box, possible
by [normalization](lean/NetSlowCoreSeven.lean) and continuity.
Choose L=min(G/2,G/(2H₀)). The [radius bound](lean/NetSlowCoreReserve.lean)
ρ≤L follows from ρ≤qλ/(4V+8λ) and q≤L/2. Then
2k(H−Y)ρ≤G≤kd, leaving at least bd/2≥L in the explicit test.
Take the positive minimum σ of the cutoff on the box. Finally
η≤J and kP≤kEJ give δ=min(σ,σ/M).

This is a sufficient condition. It does not settle the case where
R approaches E+Y while the exit rate vanishes. The broader informal
convergence result of [123](123_uniform_slow.md) remains distinct.
