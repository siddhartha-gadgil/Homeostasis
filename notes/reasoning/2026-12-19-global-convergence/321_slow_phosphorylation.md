# Global stability with slower autophosphorylation

Keep the assumptions of 320 except that F ≥ n is weakened to F ≥ 2n/5.
The same global conclusion holds (Wide.throughput). The output and
occupancy predictions in the narrower turnover band still require F ≥ n.

**Corollary at 35-fold abundance.** Under the same kinetic bounds, if
30 ≤ n ≤ 38, 2n/5 ≤ F ≤ n/2 and R ≥ 35E, omit the supply comparison.
Indeed nT ≥ 3, so (n+1)E ≤ 39E ≤ 3nTR/8. See
Wide.slow_phosphorylation in NetPhysical. Here autophosphorylation takes
at least twice as long on average as transfer catalysis in isolation.
This limits phosphate delivery enough to guarantee the free regulator
reserve. Neither association rate, transfer dissociation, output fraction
nor removal occupancy needs to be measured to apply this test. The
remaining kinetic assumptions are model conditions without a joint
experimental calibration.

## Changes to 320

With f=n/F ≤ 5/2 we have F ≥ 12. Hence n(D_rev+F+1)/(C_atp F)
is at most (7/6)(1+1/12) ≤ 32/25. Replacing 5/4 by 32/25 in
the bound on nz* still gives nc* ≤ 5p*/4 and nbR ≤ 2L when nu ≥ 8
(NetRatio). Write j=vf as in 320. In the combined upstream estimate
replace the exchange loss βj(Y−U)² by ej(Y−U)² for any ef ≤ β.

For nu ≤ 8 use the storage of 320 with upstream weights β/C_atp and
(γ+βv)/F. Choose (β,γ,e) = (2,4/3,2) for f ≤ 1. For f ≥ 1 take
(1,11/(9f),1/f). With t=γf the lower bound becomes

    (5−1/4−25/90)X²+[(10/3)(i+r₀)−1/2]C²
    +(γ+ej)U²+(β−0.2645+ej)Y²
    −βXY−βdYC−(t+βj−10r₀/3)UC−(γ+2ej)UY.

The two triangles are unchanged. Cross them first with 0 ≤ t ≤ 4/3
at fixed (β,γ,e) and then with 2/5 ≤ e ≤ 1 at β=1, γ=11e/9 and
t=11/9. The forms are affine in each factor separately, so the same
completion of squares checks 36 vertices (NetPanel, NetNormal).

For nu ≥ 8 use β=300, γ=180, e=0 and raise the weight on C² to
(10/3)n²/L. Since |1−(10/3)nq/L|≤1, the old P,H costs still apply.
The coefficients of YC and UC are 300d and 180f+300j−(10/3)n²g/L,
bounded in magnitude by 35n/3 and 27n respectively. Their combined
cost is at most (1/2+23/10)(nC)²+70Y²+80U². This leaves

    650X²+100U²+151.5Y²−300XY−180UY ≥ 0

after dropping (nC)²/30. See NetSpare and NetZone.
