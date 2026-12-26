# Free phosphorylated EnvZ and the transfer complex

Assume positive kinetics and growth, R≥35E and 0.24R≤P≤0.30R
at a positive equilibrium. Global asymptotic stability, including
uniform attraction on compact sets, holds if 16h≤a. A sufficient
kinetic condition is 4.8kR≤Q. This removes all additional rate
conditions in the earlier sixteenth results. Free ADP-bound EnvZ
is the denominator of this ratio. Its comparison with the removal
complex remains a hypothesis for measurement.

## The estimate independent of occupancy and abundance

Use [273](273_excursions.md) notation. Write D=EB on the reduced
core. The following argument also applies with any D bounding X₀
and E(V+C₀)/r, provided Y≤2D. Put b₀ for donor association,
d=b₀r, L=d+I+J+m, T₀=d+I+m, j=J/L, g=jd.

At a peak of free donor displacement the differential equation gives

    T₀ |Δp| ≤ F T + 2 I D + d D.

The ATP filter gives (1−θ)FT≤3wD, and the complex filter gives
LC₀≤3dD, so T₀C₀≤3d(1−j)D. Since w=θ(m+jd),
m+jd+d(1−j)≤T₀. Therefore

    (1−θ)|Δp|+θC₀ ≤ (2+θ)D.

For F₀=ΔLbal−(1−s)ΔZ the regulator error is

    F₀+Δr=(1−θ)Δp−θ(1−j)Δc+lΔt−δΔh.

Thus |F₀+Δr|≤3D+δH, using lT≤0.75(1−θ)D. The donor and
ATP quarter estimates also give |F₀−Δ(U+P)|≤3D+δH and, if
H≤0.5D, |F₀−Δy|≤3.25D+δH. These three differences are
exactly the errors relative to the three inputs of the balanced drift.
Consequently |F₀|≤3.25D+δH at a stationary balanced row,
since outside this interval all three contributions oppose F₀
and dilution is strict. As in [266](266_signed.md), at a signed
absolute mixed peak v we get ε(r−r(v))≤6.25D+2δH.

## Closing the comparison

With 16h≤a, the gain kR/Q≤0.265. Thus H≤0.37D by contradiction
using 0.265(0.63+0.76)<0.37. The new feedback estimate gives

    E(6.25D+2δH)≤0.322rD,
    n(X₀−H)≤(0.343na+11.5E)B,
    nH≤0.293naB+3.05D.

Also X₀−H≤5.32aB and H≤1.612aB. At the peak u of |ΔW_b| the
residual error costs (3.12−2θ)D. Compare to the stationary balanced
row using δE and |δ−b|E each at most E+(E+0.30R)/15. The mixed
gap is at least (12.8+2θ)D, covering 2K+3.3D. With 1.281G at
the mixed peak and EnA≤1.07[w+n(A+m)]G obtain Ed≤0.76aGB.
Write c₀=0.76a/E. At u, εΔy≥1.32yB.

If a(u)≥0.62a the product estimate follows immediately. For positive
sign and B≤0.15 use d≤0.123a and H≤1.612aB. Above this use the
gap to get a(u)≥(0.7675−0.293B)a, sufficient up to B=0.36.
On [0.36,1.2] use 273 with 10.5Δy≥(23.13B−3)y and

    (0.7675−0.293B)(23.13B−3) ≥ 0.76·10.5B.

For negative sign, every v in the core satisfies y(v)≤W_b(v)≤
2W_b(equilibrium)−W_b(u)≤2(P+E)≤0.66R. In the removal estimate
this multiplies the stock term by 0.66. Hence H≤1.134aB and
H≤(0.175E+0.202a)B. Split at c₀=0.17 and use
(c₀−0.17)(E−a)≥0 in the upper case to get H+c₀(a+h)B≤1.32aB.
Conclude as in 273.

## Lean

[FreeContrast](../../../LeanTheory/Design/EnvZDrivenFreeContrast.lean)
proves free_contrast, three_readings, contrast_stationary, contrast_feedback,
contrast_mixed, contrast_input and contrast_stock_gap.
[Reweighted](../../../LeanTheory/Design/EnvZDrivenReweighted.lean)
proves tilted_gap, tilted_stock, capped_removal, tilted_output,
sixteenth_global, sixteenth_test and sixteenth_example. At h/a=0.054,
n=20, Oh=10.79 and m(U+P)=9.75 the synthetic example fails both
tests in 273.
