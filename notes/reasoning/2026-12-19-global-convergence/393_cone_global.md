# A one-dimensional graph with independent exchange speeds

[cone_global](lean/NetSlowCoreThinConeGlobal.lean). In the exchange
window P of [389](389_closed_uniform.md), for sufficiently small
effective transfer η, arbitrary positive totals and positive dilution,
global asymptotic stability holds if

    I+J ≥ 2 exitSlope(P) η.

The same conclusion holds if η=J and b(r+p)≥2 exitSlope(P) η
throughout every compact invariant core. Here p and r are free
phosphorylated EnvZ and unphosphorylated OmpR, respectively.
The second criterion uses states and is harder to check.
The first compares the transfer complex's chemical exit rate
with effective delivery, allowing both to vanish. The constants
are conservative. The zero-dilution result in 389 needs no such
comparison.

## Weighted differences

Suppose failure. On each core, [392](392_linear_failure.md) gives
Z≤mobileSlope(P) η Y, hence y≤2Y. For two points in the core,
write Δ for differences and u=y+h. Put

    B₀=32P⁶, B₁=B₀+4P², B₂=B₁+2P, B₃=B₂+1,
    t=graphSlope(P) η, q=exitSlope(P) η, ω=tJ/(2η), g=1/(2P).

Take the maximum D of the absolute differences of h,a+h,a+h+z,Z
divided by B₀,...,B₃ respectively and of ω|Δc|. The
[weight choices](lean/NetSlowCoreThinConeLimit.lean) ensure
qB₃≤g, 7tB₃≤1, 8t O B₀≤q, K a≤(N+O)t and
[J≤gω, 8tJ≤qω](lean/NetSlowCoreThinConeWeight.lean).

When t|Δu|≤D, the [four cumulative rows](lean/NetSlowCoreThinConeSensor.lean)
at any maximizing sensor coordinate have signed derivative after removing
common dilution at most −gD before division by its weight. For h use
K y≤2P⁴(N+O), and K a|Δu|≤(N+O)D. For the next two rows
the successive weight increments dominate the reverse exchange terms.
The last row uses F≥1/P and J|Δc|≤gD. Thus every maximizing
normalized sensor row contracts at rate at least q after removing
dilution. At a maximizing transfer coordinate the
[transfer bound](lean/NetSlowCoreThinConeForces.lean) gives the same
rate by either exit hypothesis. Meanwhile t|Δu'+mΔu|≤qD/4.

## Projection

Maximize D²−(tΔu)² on the compact product of the core with itself.
If positive, follow a maximizing pair along complete trajectories,
using the square of a single touching row. Its derivative minus that
of (tΔu)² must vanish, contradicting the strict rate comparison.
The [general projection lemma](lean/NetSlowCoreThinConeGraph.lean)
also permits a second projected variable, a multiple of Δc.

Thus all coordinates are Lipschitz functions of u by conservation.
At either extremum of u, every derivative vanishes. Uniqueness of
equilibrium identifies the two extrema and the
[core is a singleton](lean/NetSlowCoreThinConeCollapse.lean).
