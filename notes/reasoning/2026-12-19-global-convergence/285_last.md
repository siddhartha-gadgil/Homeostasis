# A uniform margin and a last failure across protein supplies

[AreaCutoff](lean/AreaCutoff.lean) extends the compactification of
[282](282_span.md). Take a compact family of pairs $(k,a)$ of
positive kinetics and positive growth cutoffs. Assume stability for
all positive totals and all $m\ge a$ throughout this family.
Both [283](283_width.md) for weights at least one and
[284](284_exchange.md) supply such pairs. For each finite regulator
ceiling $b>0$ there is a common $\delta>0$ so that for every pair
one may use $m\ge a/(1+\delta)$ and perturb every rate by less than
$\delta$ in the chosen units, for every $0<R\le b$ and $E>0$.
Indeed use $t=a/m$. The product of the family with
$[0,1]\times[0,b]$ lies in the open stable region extended at zero
inverse growth and zero OmpR as in 282. A sufficiently small
thickening includes the claimed points. No width is estimated.

## Conditional obstruction

Suppose stability fails at some positive growth, some positive
EnvZ supply and a positive OmpR supply at most $b$. Keep the rates
fixed and allow both supplies to vary in those ranges. There is a
largest failing growth $M$, attained at finite positive supplies.
Minimize inverse growth over the closed complement of the extended
open set on $[0,1/m]\times[0,b]$. Neither added edge is in the
complement. A failure of full-dose stability means failure at an
actual finite positive dose. The maximizing supplies may differ
from the original ones.

[AreaMinimal.last_obstruction](lean/AreaMinimal.lean) gives a
minimal nonempty compact invariant set at this failure, disjoint
from all stationary points and on the boundary of the equilibrium
basin in the prescribed totals. By the contrapositive of the
connected-basin theorem, some compact invariant core omitting the
equilibrium meets the closure of its basin. A forward limit set
inside that core stays in the closure. Every descending chain of
nonempty compact cores there has nonempty compact intersection,
invariant by uniqueness of the complete orbits. Apply Zorn's lemma.
No point in the minimal set can converge to the equilibrium, since
that would put the equilibrium in the closed set. Every complete
orbit in it has the entire set as forward limit set by minimality
(Area.recurrent). This does not imply periodicity in six dimensions.

This extends the positive-growth last-failure reduction of
[156](156_last_failure.md) to a search over protein supplies.
The adjoint, transverse and matrix measure conclusions are separate
analytical steps. No counterexample is asserted.
