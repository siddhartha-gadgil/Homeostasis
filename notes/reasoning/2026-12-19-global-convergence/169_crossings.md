# A necessary repeated crossing of the removal complex level

**Theorem.** Fix compact positive ranges of all kinetics and both
totals and a compact nonnegative growth range. There exist
$\eta,T>0$ with the following property. For any nonconverging
autonomous trajectory, every sufficiently late interval of length
T contains values on both sides of $h_*$ at distance at least
$\eta$ from it. The same holds for $kay$ relative to $ka_*y_*$
and, at zero growth, for free OmpR-P relative to its set point.
The times for different observables need not coincide.

Thus even one-sided approach in the sense
$\limsup h\le h_*$ or $\liminf h\ge h_*$ forces convergence.
This does not require that h has a limit. The signal is the
amount of ADP-bound EnvZ holding OmpR-P, which differs from
both free and total phosphorylated regulator. Neither the size
of the required observation window nor a numerical sensitivity
is supplied by this compactness argument.

## Proof

Take a compact invariant interior set away from equilibria in a
prescribed class with a positive equilibrium, as in [35](35_gap.md).
Suppose $H=h-h_*$ is everywhere nonnegative. Then by
[168](168_single_input.md) the difference $v=(y+h)-(y_*+h_*)$
is everywhere nonpositive. Use invariant averages on this set.
In the notation of [161](161_flux_form.md),
\[
 [a-a_*]=Q_{az}(O[H]+m[v])-m Q_{aa}[H],
 \qquad
 a_*=(OQ_{az}-m Q_{aa})h_*+mQ_{az}(E+y_*+h_*).
\]
These follow from the free chain and $J[c]=O[h]+m[y+h]$.
Thus $[a]\le(a_*/h_*)[h]$. At the same time $y-y_*=v-H\le-H$,
so $[ay]<y_*[a]$ unless H vanishes on the measure support.
The strict inequality contradicts $[ay]=(a_*y_*/h_*)[h]$.
Vanishing H on the support forces equilibrium by 168.
For $H\le0$ reverse all the inequalities. A one-sided flux
would imply a one-sided H by the first row of 168 integrated
from the past. At zero growth the displayed identities directly
give $[a(y-y_*)]=0$ so a one-sided y forces y constant on
the support, excluded by [34](34_any_species.md).

For uniformity, if the conclusion fails, choose failing parameters
in the ranges with arbitrarily late intervals of length $2n$
missing a specified side by margin $1/n$, passing to a fixed
observable and side. Time translations to the centres at each
fixed n give segments in the omega set by compactness. Pass to
a parameter limit and a further locally uniform whole-line limit
as n increases. By the threshold, local basin and boundary
barrier arguments of 35 these omega sets avoid common open
neighbourhoods of all limiting equilibria, and the positive
equilibria vary continuously. The closure of the limiting whole
trajectory is compact invariant and interior by 04. It has the
excluded one-sided property, proving the theorem.
