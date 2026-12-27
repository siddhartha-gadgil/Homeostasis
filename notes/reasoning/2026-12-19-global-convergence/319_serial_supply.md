# Stability from a bound on serial phosphate supply

Use 318 notation. Divide all kinetic constants by the positive growth
rate and put n=J, K=N+O and

    T = (D_rev+F)/(C_atp F)+1/F+1/n.

**Theorem.** Assume positive rates and totals with

    A≤0.1, B≤0.21, K≤11, 8≤O≤10, n≥30,
    C_atp≥n, F≥n, 6D_rev≤C_atp,
    (1+1/n)E ≤ (3/8)T R.

Then the equilibrium is globally asymptotically stable, with uniform
attraction on compact sets of nonnegative starts at fixed parameters.
The association rates b and k and the transfer dissociation rate I
are arbitrary. The comparison of sensor supply with the regulator pool
replaces the previous requirement that ATP capture and phosphorylation
be close to transfer. For example T≥1/n so R≥(8/3)(n+1)E allows both
upstream rates to increase without bound. These are sufficient model
conditions, without a claim of a measured kinetic regime. See
Wide.throughput in NetPhysical and Region and Supply in NetRegime.

The older conditions C_atp≤n+3, F≤n+1, D_rev≤1, I≤1, R≥nE
imply the new supply bound because nT≥2.8. Under those extra bounds
the 35-fold prediction of 318 remains unchanged.

## Proof replacing the stability proof of 318

The reserve of 314 gives r≥5R/8 on stationary support. At equilibrium
E≥nTc* by the balances for z and t, so (n+1)c*≤3R/8 and r*≥5R/8.
Write L=n+I+1, q=bp*, u=ka*, g=br and s=ky. Thus nq≤3L/5
since qr*=Lc*. If nu≥8, the same argument as in 318 gives c*≤0.42z*.
Here nz*≤1.2[(n+1)c*+p*], since n/C_atp≤1, n/F≤1 and
D_rev/C_atp≤1/6. Hence nc*≤5p*/4 and nbR≤2L. See NetRatio.

Keep the six deviation rows of 318 and write d=n/C_atp, f=n/F.
Rescaling the two middle squares separately gives

    YY'/C_atp ≤ Y(X−Y+dC)+U²/24,
    UU'/F     ≤ U(Y−U+fC).

Use Y(U−Y)≤U²/4 for the first. See NetResidual.

### nu≤8

Put W=P/n and let l=1/(L+bR). Take half of

    W²+8X²+2Y²/C_atp+1.5U²/F+3l C²+H²/25.

Use the W,X,H estimate of 318 with α=8. The remaining mixed
term in W is (1−3lnq)WC≤(W²+C²)/2 because 0≤lnq≤3/5.
Let i=lL and j=lg. Dropping 3lqC² from the losses, the negative
derivative less W²/8 is bounded below by

    (8−1/4−64/90)X²+[3(i+j)−1/2]C²+(3/2−2/24)U²+1.578Y²
      −2XY−2dYC−(1.5f−3j)UC−1.5UY.

Now d,f belong to [0,1] and (i,j) is in the triangle with vertices
(1,0),(0,5/8),(0,1) by the reserve bound and r≤R. Complete squares
in X,C,U leaving Y at the twelve vertices of this product, then
interpolate. NetPanel and NetNormal check the calculation. The varying
weight l keeps the two binding coefficients bounded even when both
association and dissociation are fast.

### nu≥8

Keep w,j,t of the corresponding case in 318. Take half of

    P²+1400X²+500Y²/C_atp+500U²/F+(2n²/L)C²+wH².

The mixed terms with P cost at most
7P²/8+(nC)²/2+200X²+tH² since |1−2nq/L|≤1.
Use the same H estimate as in 318. Now

    500dYC+(500f−2n²g/L)UC ≤ 1.5(nC)²+95(Y²+U²)

since ng/L≤2, n≥30. Dropping nonnegative losses yields

    −Vstorage'−P²/8 ≥ 650X²+380U²+320Y²−500XY−500UY ≥ 0.

Indeed the three diagonal coefficients before rounding down are
1400−200−550, 500−95−500/24 and 500−95−5−1400·0.0525.
Complete squares in X and U. NetSpare checks the estimate. As in
318 stationary polarization now gives the result (NetZone, NetWhole).
