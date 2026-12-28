# A differential certificate for a positive transfer delay

Use physical notation, with s=∂+m, G=D+F and R=CF here only. For
ℓ>0 and 0≤4τ≤ℓ introduce polynomials

    P=1+ℓs+ℓτs²,   W=ℓ+ℓτs,   M=s(s+C+G)+R.

Use j for the deviation of successful transfer flux, T=Pj for the
ATP-bound flux, U=(s+C+G)T+RWj for CF times the pool z+t+p+c.
The desired linear relations on a graph path a=φ(d), d=a−y are

    ARa=MT−Rj+B(s+G)T,    −R d'=MT+OU+R(Oa+md).

The [certificate](lean/NetSlowCoreAbundantDelayCollapse.lean) forces
a and X=(j,j',j'',T,T',U) to vanish on a bounded complete path when

    3CF ≤ 2(D+F)(C+D+F).

The hypotheses require X and its derivatives to be continuous readings
of the bounded state, with U'=MT−Rj−mU and the equations above.
The connection to the original system is a separate step. This condition
includes C≤F or 2D≥F and requires no comparison of A and O.

## Quadratic storage without a positivity assumption

Use lower-case k,p,h,w and capitals H,n,b,c for polynomial coefficients
as follows

    P=p+h∂+k∂², W=w+k∂, M=H+n∂+∂², b=m+G, c=m+C+G.

Let Z=MT−Rj+B(s+G)T. The [identity](lean/NetSlowCoreAbundantDelaySupply.lean)
for the [quadratic form S](lean/NetSlowCoreAbundantDelayForm.lean) is

    Z(MT+OU) = S' + d₀j² + d₁(j')² + d₂(j'')² + d₃(j''')² + (T'')² + OmU².

To derive S, use Z=sU+B(s+G)T for the term ZU and the original
expression for ZMT. Collect total derivatives using the product rule.
The [remaining coefficients](lean/NetSlowCoreAbundantDelayMargin.lean)
have d₀,d₁,d₂>0 and d₃≥0. In particular h²−2pk≥2k and
bc≥3R/2 control the ambiguous term
bc(h²−2pk)+R(bmk²−w²+k) in d₁.

Add AR² times the primitive of φ from zero to d to S.
The [negative derivative](lean/NetSlowCoreAbundantDelayEnergy.lean)
is the sum of the six losses above and AR²(Oa²+mad). Vanishing loss
forces X=a=0 by the [linear relations](lean/NetSlowCoreAbundantDelayJet.lean)
and monotonicity makes the primitive zero there. The total storage may
have either sign. If it were positive at a point, the dissipation on
its past would be bounded below by compactness, contradicting bounded
storage. Apply the same argument to negative storage in reversed time
to exclude a negative value. See [both_ends](lean/NetSlowCoreAbundantDelayDescent.lean).
