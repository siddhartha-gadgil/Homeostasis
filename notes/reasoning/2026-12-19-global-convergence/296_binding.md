# The two binding directions cannot both be invisible

[Binding.visible](lean/VariationReach.lean) proves the strict input inequality
of [156](156_last_failure.md) directly from the weak matrix identities.
In the six coordinates of [153](153_periodic.md), let b and d denote
the changes from the two association reactions, namely c minus r and
h minus a in coordinate-vector notation. Then
$$
\int (z b)^2+(z d)^2\,d\mu>0.
$$
This proves a joint assertion. It gives no separate lower bound on
either reaction and no claim about the size of an experimental response.

## Algebraic proof

Call a fixed redistribution v invisible if z v vanishes throughout the
support. If z Df(x)v agrees there with z w for a fixed redistribution w,
then w is invisible too. Indeed subtract the constant-weight quadratic
identities for w and v+w. On the support the difference is twice
the square of z w. [Continuity](lean/VariationVisible.lean) finishes
the argument.

Suppose both binding directions were invisible. The [Jacobian](lean/VariationBinding.lean)
is the first-order operator L, minus dilution, plus two terms in the
binding directions. Thus invisible redistributions form an L-invariant
space. Write A,Z,T,H,C,U for the six unit directions in the order
a,z,t,h,c,r, with protein totals restored. The images of C−U and H−A
give invisibility of Z−U and of $k_0(Z-A)-k_{10}U$, using zero-based
Lean rate indices. Since LU vanishes, applying L again gives invisibility
of LA, hence Z−A. This forces U, Z, A, H and C to be invisible.
The image of Z−U then gives T. All six span the tangent space,
contradicting normalization. See [the column identities and proof](lean/VariationReach.lean).

[Variation.global_of_binding](lean/VariationInputTest.lean) now permits
a nonnegative test derivative that is strict only on directions detecting
at least one binding reaction. Tests can vary with that direction and
state. As in [295](295_support.md), every test must remain nonnegative
on the entire candidate set of states and covectors. Finding such tests
for the remaining kinetic regimes is open.
