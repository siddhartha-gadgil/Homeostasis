# Remaining slow-transfer failures must have small mobile EnvZ

[thin_failure](lean/NetSlowCoreShiftFailure.lean) proves the following
reduction of [123](123_uniform_slow.md). Fix P≥1 bounding
1/A,1/B,1/C,A/B,B/A,C/D,D/C,F,1/F,O,1/O. For sufficiently small
effective transfer η, failure of global asymptotic stability implies

    P(a+z+t+h) < Y

at every point of every admissible compact invariant core. Here Y is
the undiluted free OmpR-P set point. The usual threshold and exclusions
apply at zero growth. P may be increased arbitrarily before choosing
the cutoff, so the entire mobile pool relative to Y must vanish along
any sequence of failures with η tending to zero in a fixed rate window.

Indeed adjoin the equilibrium and take the maximum Q of a+z+t+h.
If Y≤PQ, the comparison of [383](383_active_pool.md) gives
Q≤massLimit(P) a* at sufficiently small growth. Growth bounded away
from zero is already covered by [382](382_six_growth.md).
The reverse set-point estimate
[N+O ≤ P(P+P²)P² K Y](lean/NetSlowCoreShiftThin.lean) now bounds
(N+O)/(K a*) by a constant depending only on P. Apply
[387](387_positive_reserve.md) with this enlarged window.
