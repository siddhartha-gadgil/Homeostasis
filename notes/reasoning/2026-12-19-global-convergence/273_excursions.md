# Bounding large output excursions by sensor conservation

With positive rates and growth, R≥35E and 0.24R≤P≤0.30R, global
asymptotic stability follows from 25h≤a, or sufficiently 7.5kR≤Q.
This is a conditional prediction. The relative abundance h/a concerns
the removal complex and free ADP-bound sensor. The stimulated output
measurements do not establish this comparison.

## A second estimate for free output

Use [272](272_local_donor.md) notation, with y for free OmpR-P.
All sensor coefficients in W_b−y belong to [0,1], so

    0 ≤ W_b(x)−y(x) ≤ E.

At x attaining V=max|ΔP|, this gives V≤|ΔW_b(x)|+E+H.
At a positive maximum u of |ΔW_b|, Δy(u)≥V−2E−H.
Since V=rB−C₀ and C₀≤E, we have Δy(u)≥rB−3E−H.
This complements the linear estimate at small B.

## Quantitative proof

As in 272, kR≤0.17Q and X₀−H≤5.2aB give

    H≤0.30EB, H≤1.014aB, nH≤0.23naB+1.96EB.

Keep θ in the residual cost (3.05−2θ)EB. Then the mixed gap
is at least (10.3+4θ)EB, covering twice K and 2.1EB.
Use 1.254G at the mixed peak, input coefficient 0.535 and
EnA≤1.05[w+n(A+m)]G. Since 0.535·1.254·1.04+0.23·1.05<0.94,
we get Ed≤0.94aGB. Write c=0.94a/E. At the residual peak,

    εΔy≥1.34yB,   d+c(a+h)B≤0.94aB.

If a(u)≥0.705a, the product estimate follows from 0.705·1.34>0.94.
For ε negative with a(u) smaller, we need H+c(a+h)B≤1.34aB.
For c≤0.31 use H≤1.014aB. Above that, (c−0.31)(E−a)≥0 gives
ca≤1.25a−0.31E, so 0.30E+1.04ca≤1.34a.

For ε positive and B≤0.13, d≤0.123a and H≤1.014aB suffice.
Otherwise the gap gives nX(u)≥0.83na+1.96EB, so
a(u)≥(0.79−0.23B)a. This suffices up to B=0.36. For larger B
the new estimate gives 10.5Δy(u)≥(23.2B−3)y by r≥0.70R−E,
y≤0.30R and R≥35E. On [0.36,1.2] concavity yields

    (0.79−0.23B)(23.2B−3) ≥ 0.94·10.5B.

Thus a(u)Δy(u)≥0.94ayB. The stationary contradiction is as in 271.

## Lean

[Reweighted](../../../LeanTheory/Design/EnvZDrivenReweighted.lean)
contains residual_range, tilted_stock, tilted_output, four_percent_global,
four_percent_test and four_percent_example. The synthetic example at
h/a=0.035 and n=20 fails both tests of 272. Oh=10.6 exceeds m(U+P)=9.75.
