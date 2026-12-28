# Global stability in OmpR excess by a finite coefficient test

[PhaseJet.global_test](lean/NetSlowCoreAbundantJetGlobal.lean).
Fix P≥1 bounding A,B,C,D,F,N,O, the reciprocals of A,B,C,F,O
and the ratios A/B,B/A,C/D,D/C. Fix any bound M and margin δ>0.
There is a uniform H>0 such that global asymptotic stability holds
for R≥HE if the coefficient test below passes and either

* KE≤M, or
* 3CF≤2(D+F)(C+D+F).

K denotes the removal association rate. Thus under the ATP comparison
there is no restriction on K. Growth m≥0 is arbitrary subject to
the test. As usual at m=0 require R above the closed set point,
prescribed totals and exclusion of the absorbing corner. All
nonnegative starts are allowed for m>0. The abundance cutoff is
existential. The result gives no calibrated cutoff for a culture.

## Evaluating the test

Use the actual R and rates. Set ℓ=(bR+I+J)/(bRJ), τ=1/(bR+I+J).
Take U≥V≥0 with U+V=ℓ and UV=ℓτ. Write s=m+w, and form

    P₁ = (1+Us)(1+Vs),   W = U+V+UVs,
    Z = ((s+B+C)(s+D+F)−CD)P₁−CF,
    T = Z + A(s+D+F+C)P₁ + ACF W,
    Q = (s+O)T+ACF.

Let p and b₁ denote the coefficient vectors in w of
(s+N+O)Zs and wQ. The [Lean recurrences](lean/NetSlowCoreAbundantJetCoefficients.lean)
compute these in degrees 0 through 6. Require the seven diagonal
entries of [427](427_derivative_certificate.md) to be nonnegative
and the entry of index 1 to be at least δ. The entry of index 0
vanishes. This condition is a finite calculation and is distinct
from the still unformalized assertion in [127](127_finite_abundance.md)
that certain simple inequalities imply it.

## Constructing the six derivatives

Use [425](425_first_sign.md) for the normalized filter. Write
H₁=Ui+Vj and replace s by m+∂. The polynomial T has constant
term T₀=B(D+F)+A(D+F+C)+ACFℓ in s. The state reading

    L = CFz+(B+C+A)(Ft+(D+F)H₁)+C(A−D)H₁+ACF UVj

satisfies sL=−ACFh−T₀j by the [stage balances](lean/NetSlowCoreAbundantJetTail.lean).
Consequently the [lift](lean/NetSlowCoreAbundantJetLift.lean)

    g = (ACF(y+h)−OL)/(ACF+OT₀)

satisfies sg=j even at zero dilution. The algebra of concentration
and flux readings is [closed under differentiation](lean/NetSlowCoreAbundantJetClosure.lean).
Thus g through its sixth derivative are continuous readings X,
including at zero transfer durations. The filter recovers Ft, CFz,
ACFa and ACFy, giving the [product identity](lean/NetSlowCoreAbundantJetReduction.lean)

    (pX)(b₁X) = (N+O+m)(ACF)²(a+ηa')y'.

The [closed test](lean/NetSlowCoreAbundantJetClosed.lean) persists
under the bounded-binding limit. Hence [427](427_derivative_certificate.md)
excludes such failures. For large KE use [421](421_delay_global.md).
