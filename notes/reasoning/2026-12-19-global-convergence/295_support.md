# Full support over the chemical set and a local strictness criterion

[Variation.last_full](lean/VariationFull.lean) gives one probability
measure satisfying all the weak identities of [294](294_measure.md)
whose support projects onto the whole minimal set T. This does not
claim that every covector over each state is in the support.

## Proof

Enlarge the space of gradients used in separation to allow continuous
potentials with a derivative [along the lifted flow](lean/VariationTemporal.lean)
at the points in question. This includes the earlier gradients. For
continuous w define
$G(x,z)=w(x)\|zP\|^2$. If the lifted flow is denoted by L, use the
potential $\int_0^t G(L_s(x,z))\,ds$. Its derivative along the flow
is the [difference of endpoint values](lean/VariationWindow.lean).
The linearized flow preserves redistributions in both directions.
Consequently the restriction of a transported covector depends only
on its original restriction, and remains nonzero if initially nonzero.
After normalization the [integrated identity](lean/VariationCarry.lean)
is
$$
\int w(x_t)\|z_tP\|^2\,d\mu = \int w(x)\,d\mu .
$$

Take w to be distance to the projection of the support. This projection
is nonempty and compact. The right side vanishes, so the continuous
nonnegative integrand on the left vanishes everywhere on the support.
The weight there is positive. The projection is therefore invariant
in both directions and [minimality gives equality](lean/VariationSupport.lean).

## Consequence for exclusion

[Projection.rigidity](lean/VariationRigidity.lean) shows that **at each**
state of T there is a single normalized direction annihilating every
nonnegative test derivative simultaneously. Indeed, any support point
above that state works. Each continuous nonnegative derivative with
zero integral vanishes everywhere on the support.

[Variation.global_of_nonnegative](lean/VariationRigidity.lean) thus
requires strictness at only one state per candidate minimal set, covering
every eligible direction there. Different directions may use different
tests. Each test must be nonnegative throughout the candidate set of
states and directions. As in [293](293_extrema.md), certify each growth
at least m or use established stability at that growth. This does not
yet give the requisite inequalities for arbitrary kinetics.
