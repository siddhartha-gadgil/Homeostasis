# Comparing ADP release only with catalysis

Use the stimulated range of [254](254_balanced.md), including positive
growth and rates. Write d=D+F+m and L=A+m.

**Theorem.** A≥F and h≤0.04a imply global asymptotic stability and
attraction uniform over compact sets of nonnegative starts. The kinetic
alternative to the occupancy test remains 0.30kR≤0.04Q. See
`catalytic_global` and `catalytic_test` in `EnvZDrivenCatalyticGlobal.lean`.

Thus only the productive exit from the ATP state enters the comparison
to ADP release. Measuring overall ADP production in a kinase assay
does not by itself measure the rate of dissociation of bound ADP.
The comparisons are conditional and require experimental validation.

## Proof

Use 255 for A≥D+F and 230 for α≤2 or O≤15m. Return to the radius
d₀=max(X,E(V+C₀)/r) of 254. Assume it is positive. The two filters
give Y≤3d₀ and C₀≤4d₀. If C≥4d then FC/(C+d)²≤0.16, improving the
ATP tracking coefficient from 1/4. Thus the sum of the two tracking
coefficients is at most 0.41, giving Y≤(1.41/0.59)d₀≤2.4d₀. See
`parallel_refined` and `parallel_rates` in `EnvZDrivenParallel.lean`.

The steady identities give nBz=Ft≤Lt and 2Bz≤Lt since α≥2 and
F(D+F+m)≤L(D+F). Thus 3a≤E and na≤E. The slow-release comparison

    L(z+t)(X−H) ≤ Bz(Y−X)

gives n(X−H)≤3d₀. The complex peak at scale b satisfies

    Q bH ≤ kR max(0,b(X−H)) + kbaV.

Use kR≤0.17Q and EV≤rd₀≤0.76Rd₀. At b=n this gives nH≤0.68d₀.
At b=1, if H>0.19d₀ then X−H≤0.81d₀, giving
H≤0.17(0.81+0.26)d₀, a contradiction.

If C≥4d, then 2(X−H)≤Y−X when X≥H, giving X<d₀ by
Y≤2.4d₀, and T≤X+Y≤3.4d₀. Otherwise t≤4z, so
L(z+t)≥2.5Bz. Now 2.5(X−H)≤Y−X when X≥H, again giving X<d₀,
and T≤0.8(X+Y)≤3.2d₀. See `BalanceRow.branch_control`.

At a peak of the weighted nucleotide contrast its magnitude is at
most γ(D+F−A)T/L+nH≤T+nH since γd=F≤L. Thus 254's correction
cost is at most 7.1d₀+δH and V≤18.2d₀+2δH. Since
22.2E+0.38δE<r as in 255, E(V+C₀)<rd₀. This contradicts
the definition of d₀ and zero radius gives recovery as in 254.

## Separation

`catalytic_family` takes E=m=1, R=35, P=9.45, A=F=155, B=78.015,
C=2(D+156), with arbitrary D>0. All other rates and concentrations
are fixed as in the example of 255. The old ordering fails throughout
and D/F is unrestricted even at fixed equilibrium. This example
varies capture together with dissociation.
