# A sixth-order differential certificate

[PhaseJet.exclude](lean/NetSlowCoreAbundantJetTest.lean) is a sufficient
test for excluding the hypothetical paths in [425](425_first_sign.md).
Suppose g and its first six derivatives are continuous readings of
the state and j=mg+g'. Write X for the seven readings. Suppose the
product of two constant linear forms pX and bX equals a strictly
positive multiple of (a+ηa')y'. Then it suffices that all entries
of diagonal(p,b) are nonnegative with the entry of index 1 positive.

The [algebraic identity](lean/NetSlowCoreAbundantJetForm.lean)
writes the product as the [derivative](lean/NetSlowCoreAbundantJetDerivative.lean)
of an explicit quadratic form plus a sum of squares. The coefficient
of the square of derivative k is

    Σ_{i+j=2k} (−1)^(i−k) pᵢ bⱼ .

In particular dissipation zero forces g'=0. Along each complete
limiting path of [426](426_two_ends.md) this makes g and therefore
j constant. This avoids a strict positivity requirement on any
higher coefficient, including when the transfer stages collapse.

For [127](127_finite_abundance.md) the intended forms are the
coefficients in ∂ of (s+N+O)Z(s)s and ∂Q(s), with s=m+∂.
The state realization and verification of the coefficient
inequalities are separate remaining obligations.
