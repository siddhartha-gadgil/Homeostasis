# Effective ATP capture suffices for global stability

Use the notation of 319, with rates divided by positive growth. Replace
both C_atp ≥ n and 6D_rev ≤ C_atp by the single inequality

    n(D_rev + F)/(C_atp F) ≤ 7/6.

Keep every other condition of 319, including F ≥ n and the supply
bound. The same global stability and compact attraction conclusions
hold. See Wide.throughput and Wide.upstream in NetPhysical.
Wide.effective_of_separate in NetRegime proves inclusion of 319.
For example, C_atp = 2n and F = 2D_rev with D_rev ≥ n allow unbounded
D_rev/C_atp. Also C_atp = 0.95n, D_rev = 0.05n, F = n are allowed.
In both examples take R ≥ (8/3)(n+1)E to ensure supply.

The time spent waiting for ATP capture can include many attempts.
Absent dilution and competing reactions, each bound ATP encounter
succeeds with probability F/(D_rev+F). The mean cumulative time
waiting for capture is thus (D_rev+F)/(C_atp F). This interpretation
concerns one part of the serial time T. The growing model and the proof
keep all competing reactions. No individual release limit independent
of the capture and phosphorylation rates is needed. This is a model
prediction with no claim of joint experimental verification.

## Replacement proof for 319

Write d=n/C_atp, f=n/F, v=D_rev/C_atp and j=vf. Thus d+j≤7/6 and
0≤f≤1. The estimate in NetRatio becomes

    nz* ≤ (5/4)[(n+1)c*+p*]

since d+j+d/F ≤ (7/6)(1+1/30) ≤ 5/4. When nu≥8 this and
c*≤0.42z* still give nc*≤5p*/4 and nbR≤2L.

For nonnegative β,γ, combine the two upstream rows before estimating

    β YY'/C_atp + (γ+βv) UU'/F
      ≤ βY(X−Y+dC) + γU(Y−U+fC) + βjUC − βj(Y−U)².

The terms involving exchange give exactly −βv(Y−U)² before weakening
v to j and dropping the two dilution losses (NetResidual).

For nu≤8 take half of

    (P/n)²+5X²+2Y²/C_atp+(4/3+2v)U²/F+(10/3)l C²+H²/25.

Use the same estimates as 319 with α=5 and |1−(10/3)lnq|≤1.
Write i=lL, r₀=lg. The negative derivative less (P/n)²/8 dominates

    (5−1/4−25/90)X²+[(10/3)(i+r₀)−1/2]C²
    +(4/3+2j)U²+(2−5·21/400−1/500+2j)Y²
    −2XY−2dYC−(4f/3+2j−10r₀/3)UC−(4/3+4j)UY.

Complete squares at the 18 product vertices of the triangle for
(i,r₀) in 319, the segment 0≤f≤1 and the triangle d,j≥0, d+j≤7/6.
Interpolate as in 319 (NetPanel, NetNormal).

For nu≥8 take half of

    P²+1400X²+300Y²/C_atp+(240+300v)U²/F+(2n²/L)C²+wH².

Retain the P,H estimates of 319. The two mixed terms
300dYC and (240f+300j−2n²g/L)UC cost at most
(nC)²/2+70Y² and (nC)²+100U² respectively, since the coefficient
magnitudes are bounded by 35n/3 and 20n. Dropping the exchange
square gives a lower bound on the negative derivative less P²/8 of

    650X²+140U²+151.5Y²−300XY−240UY ≥ 0.

Complete squares in X,U (NetSpare). Stationary polarization finishes
as in 319. The narrower 35-fold prediction keeps C_atp≥n.
