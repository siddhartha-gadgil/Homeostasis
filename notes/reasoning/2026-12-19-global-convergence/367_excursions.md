# A quantitative Bendixson estimate for almost returns

[Lean statement](lean/NetSlowCoreEnergy.lean), with the compact-set approximation
in [Flux](lean/NetSlowCoreFlux.lean) and the return construction in
[Visits](lean/NetSlowCoreVisits.lean).

Consider a compact nonempty set S, continuous planar coordinates z and
continuous velocities (f,g). For pairs in S with equal second coordinate
and increasing first coordinate assume Δf ≤ A Δx and |Δg| ≤ C Δx.
For equal first coordinate and increasing second coordinate assume
Δg ≤ B Δy and |Δf| ≤ C Δy. Suppose A+B < 0 and C > 0.

There is K > 0 independent of trajectory, duration and disk such that
every injective C¹ projected arc γ with continuous lift in S, velocity
(f,g), endpoints in the closed disk of radius r > 0 and interior avoiding
the open disk satisfies

    ∫ |γ′|² dt ≤ K r.

This controls even an excursion with very long duration. For example a
fixed positive time spent with speed bounded below by a fixed positive
number is incompatible with arbitrarily small return radii.

## Proof

Close the arc by a straight chord. Strict convexity puts the open chord
inside the disk, giving a Jordan curve. Use the two possible signs σ
of its orientation. With d = −(A+B)/(2C), rotate and scale the field to

    (F,G) = (f + σ d g, g − σ d f).

Its directional upper bounds are A+dC and B+dC, summing to zero.
Smooth approximations preserving these bounds exist by the construction
in 366. Clipping the monotone residuals before restoring the linear
parts keeps their values uniformly bounded on the disk centered at
zero containing z(S) and every chord. The bound is independent of the
approximation tolerance. This extra step matters because the chord
may leave z(S).

Green's theorem bounds signed outward flux along the arc by the absolute
flux on the chord, at most 2Lr for a common component sum bound L.
On each fixed arc uniform approximation suffices to pass to the limit
since the speed is bounded there. Along the lifted trajectory the signed
flux density is exactly d times squared speed. Use the larger bound
from the two orientations.

## Application still to prove

The slow-transfer projection in 365 supplies the directional signs.
The cross estimates require transferring Lipschitz bounds through the
chart. To exclude a nonstationary accumulation point, one must also
show that repeated visits near it yield excursions with a uniform
positive lower bound on the integral. The lemma between_visits selects
the last and first contacts bracketing a prescribed outside interval.
The lemma action_mono transfers a lower bound on that interval to the
whole excursion. Neither this estimate nor absence of periodic orbits
alone proves global convergence.

## Update on regular points

[Pass](lean/NetSlowCorePass.lean) now supplies the lower bound and the
resulting contradiction for a regular point p. Assume speed bounded by
M and a signed coordinate relative to p whose derivative is at least
ρ > 0 within distance R, where squared speed is at least ρ².
Set τ = R/(4M). After a visit within r < R/2 the next 2τ units of
time stay within R. If 2r ≤ ρτ, the second half of this interval
lies outside the open r-disk and costs at least ρ²τ. A visit after
this interval forces ρ²τ ≤ Kr. Taking r sufficiently small excludes
arbitrarily separated pairs of visits to every neighborhood of p.
The application needs to identify projected stationary points and
handle approach to the same stationary point in both time directions.
