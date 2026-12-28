# Slow transfer with a large equilibrium pool of ADP-bound EnvZ

[large_reserve](lean/NetSlowCoreDampedGlobal.lean) proves the following.
Fix P≥1 bounding 1/A,1/B,1/C,A/B,B/A,C/D,D/C,F,1/F,O,1/O in common
time units. There exist δ,L>0 depending only on P such that

    η=min(J,b(E+R)J/(I+J)) ≤ δ,        K a* ≥ L(N+O)

imply global asymptotic stability. Here a* is the positive equilibrium
concentration of ADP-bound EnvZ, K is association with free OmpR-P,
N dissociation and O catalytic removal. At positive growth every
nonnegative start is allowed. At zero growth assume R above the set
point, fix the totals and exclude the absorbing state. Attraction is
uniform on compact sets of admissible starts at fixed parameters.

The second ratio compares the association rate experienced by free
OmpR-P at equilibrium with the total chemical exit rate from the removal
complex. A large total sensor pool alone does not ensure the inequality.
The proof gives no calibrated thresholds. Both nucleotide exchanges
can become arbitrarily fast independently, and dissociation N is unrestricted.

## Reduction

For growth bounded below use [382](382_six_growth.md). Otherwise
m≤1 and m P rateLimit(P)≤1. Increase L to at least P⁴. Then
Y≤a* by [damped_reserve](lean/NetSlowCoreDampedReserve.lean), so
[383](383_active_pool.md) bounds Q by a constant times a* on the core
with equilibrium adjoined. Consequently M, the maximum sum of absolute
deviations of a,z,t,h,y, satisfies M≤T a*. Also K y*≤T(N+O) by
the equilibrium h balance. T depends only on P.

## Energy argument

For M>0 use deviations divided by M. Write X for mobile sensor deviation,
U for pooled output deviation, x for ADP-bound sensor deviation, Y₁ for
free output deviation, and p=min(2,a*/M). By [381](381_pool_growth.md)
if |X| and |U| are bounded by l throughout, then the five-coordinate
magnitude is at most 7(1+2P)l. Thus for sufficiently small fixed l>0
one of the pools reaches l ([pool_witness](lean/NetSlowCoreDampedWitness.lean)).

Use the energy of [384](384_damped_output.md) with d small. The
[coefficient bounds](lean/NetSlowCoreDampedBox.lean) permit the first
two coefficients to approach zero while keeping the mobile coefficient,
free sensor losses, p and p/O bounded below. Choose the uniform error ε
from [385](385_damped_gap.md) first. Then take d small enough that
(2+C)d≤ε for C=P+1+T, and L large enough that d²L≥3 and εL≥4C.
For sufficiently small η the pooled output floor and the damped
derivative estimate apply. The points at the energy maximum and the
pooled excursion violate the compact gap
([damped_exclude](lean/NetSlowCoreDampedExclude.lean)).
Hence M=0, and transfer and conservation determine all remaining
coordinates ([damped_uniform](lean/NetSlowCoreDampedUniform.lean)).

This covers the large normalized equilibrium sensor regime in
[123](123_uniform_slow.md). The bounded and vanishing normalized pool
cases remain to be completed in Lean for independent exchange speeds.
