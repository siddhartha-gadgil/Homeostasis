# ATP residence and the donor comparison

Use [251](251_supply.md) notation. Write d=D+F+m. Choose any
0 ≤ ρ ≤ 1 with ρ(A+m) ≤ d. In the stimulated range, it suffices that

    99U ≤ z+ρt,    h ≤ 0.018a.

The whole ATP pool counts when A ≤ D+F. For faster ADP release
one can take ρ=d/(A+m). No separate ADP fraction is needed.
See `Driven.residence_partition` and `residence_slow` in
`EnvZDrivenSupply.lean`. The earlier criterion takes ρ=0.

## Peak comparison

Write X,H,T,Y for absolute peaks of ADP stock, removal complex,
ATP and donor deviations. Let Z be the absolute peak of CΔ(a+h)−BΔt,
with B the ADP capture constant. For 0 ≤ w ≤ 1 with wd ≤ A+m,

    (A+m+wC)(X−H) ≤ 2BY.

Suppose X>H. At the contrast peak for A ≤ D+F,

    dZ ≤ C(D+F−A)X+AC H ≤ dCX−wdC(X−H).

For A ≥ D+F one has Z ≤ BT+CH and T ≤ Y+H.
In either case use (A+m+B+C)X ≤ Z+BY+AH.
These are `residence_stock` and the nucleotide peak estimates.

Choose w=ρ(A+m)/d so (A+m+wC)z=(A+m)(z+ρt). The stationary
identity Bz=(A+m)a+mh now gives 2BU ≤ 0.022(A+m+wC)a.
This recovers the relative ADP estimate of 251. Its remaining
steps use only 99U ≤ z+t. See `residence_gain` in
`EnvZDrivenResidence.lean`.

## Kinetic and example consequences

In `EnvZDrivenSupplyTest.lean`, `residence_test` replaces
99CF/d in the test of 251 by 99CF/(d+ρC), using the same transfer
and removal estimates. This reduces the dependence on ATP capture
at high ATP occupancy. The rate inequalities still require testing.

In `EnvZDrivenResidenceFamily.lean`, `residence_family` and
`residence_unbounded` change the example of 251 to z=a=u,
t=0.994−2.01u, B=2.01, C=(F+2)t/u and F=29.456/t.
The donor ratios to free and ADP-bound sensor and the productive
competition ratio can all exceed any prescribed bound together.
The example has fixed removal flux and 27 percent phosphorylation.
The growing capture and catalytic rates make this a mathematical
separation from the previous sensor tests.
