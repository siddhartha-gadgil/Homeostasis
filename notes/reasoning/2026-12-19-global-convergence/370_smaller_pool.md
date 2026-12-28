# 370. Slow effective transfer with either protein pool bounded

[Lean theorems](lean/NetSlowCoreEffective.lean). Fix A,B,C,D,F,N,O
and M positive in the notation of [361](361_slow_certificate.md).
There is a single δ > 0 such that

    k min(E,R) ≤ M,   η = min(J,b(E+R)J/(U+J)) < δ

imply global asymptotic stability. All rates and totals are positive.
At m > 0 allow all nonnegative starts. At m = 0 require R > Y and
the prescribed totals excluding the absorbing state p = E, y = R.
Attraction is uniform on compact sets of admissible starts for each
fixed parameter choice.

No lower bound on U+J is needed. Sensor dosage can be arbitrarily
large at fixed removal association k and fixed OmpR total, including
when dissociation and phosphate delivery both become slow. Conversely
at fixed sensor dosage and k the regulator dosage is unrestricted.
The cutoff is qualitative. This does not give a common relaxation time
or require that free phosphorylated regulator be abundant.

## Capacity version

Write P = min(J min(E,R), bERJ/(U+J)). The maximum transfer flux on
a compact invariant core is at most P. With a possibly smaller cutoff
one can instead assume

    kP ≤ MJ,    η < δ,    kP < δ.

Indeed [capacity_global](lean/NetSlowCoreCapacityGlobal.lean) only
needs kP ≤ MJ and sufficiently small J. When J is at least that fixed
cutoff, U+J has a lower bound and 361 applies. The smaller-pool
criterion follows from P ≤ η min(E,R) and η ≤ J. The condition
kP ≤ MJ also permits both totals to grow without bound at fixed k
if association is sufficiently weak compared with exit.

## Proof for small J

Assume failure with kP ≤ MJ. In the five-coordinate test of 361 take
the damping parameter q = WJ. A sufficiently large fixed W gives
both the strict gain inequality and the equilibrium output estimate
provided kmE ≥ B J with B fixed sufficiently large. In detail take W
larger than both the gain coefficient divided by the minimum weight
and (1+N/O)(2f+1)M. The remaining supply condition is

    (B₁+C+1)((A+1)W + loss M)J ≤ k B₁ mE

where B₁ denotes the second kinetic rate and loss is the constant in
the ADP minimum estimate. Thus [kmE ≤ BJ](lean/NetSlowCoreLinear.lean)
for a constant B depending only on M and the seven rates.

Let C₀=M+B. Now kP,kmE ≤ C₀ J ≤ 1. The two weighted sensor estimates
of 361 give ky ≤ k times the earlier ceiling and

    kZ ≤ A₀ J,   Z = a+z+t+h,   A₀ = (w+f)V(2C₀)/t₀,

where w,V,t₀,f are the second sensor weights in 361. This follows by
using mE+P in the maximum estimate. In particular ku ≤ H for H equal
to the scaled ceiling plus one and kc ≤ C₀ by the capacity bound.

[369](369_no_floor.md) already covers kE ≤ 4(C₀+H)+2(1+C₀). Beyond
this bound the [scaled state estimates](lean/NetSlowCoreScaled.lean)
give m ≤ C₀J, p ≥ E/2 by conservation and r ≥ R−E/4. Thus for any two
states x,z on a core,

    4(r(x)+p(z)) ≥ R+E.

Use the one-coordinate projection with weight TJ on the pooled
output and TJ/2 on the transfer complex. Choose fixed Q small for
sensor damping, T large enough to absorb the input k a ≤ A₀J, and
q₀ ≥ 8 large enough for 4TO ≤ q₀t₀. The graph estimate applies if
U+J ≥ 2q₀J or b(R+E) ≥ 8q₀J by the displayed lower bound for both
orders of a pair. It would make the core a singleton.

Consequently on a nonsingleton core both U+J and b(R+E) are O(J).
The same weights with the planar criterion now give
[the two-coordinate bound](lean/NetSlowCoreLarge.lean) with constant
TJ/t₀. All constants are [uniform](lean/NetSlowCoreCapacityChart.lean)
over the permitted parameters. The corrected secants, Green theorem
and excursion argument of [368](368_slow_global.md) exclude any
nonconstant complete trajectory. This proves the capacity version.

A sequence of failures at fixed seven rates and J tending to zero
would therefore require kP/J to tend to infinity. In particular both
kE and kR must diverge.
