# A reserve of free OmpR and arbitrarily fast transfer association

Keep the inventory notation of 313 and write r for free OmpR. Since
R−r=y+h+c and T−a=1/J, the same support bound gives

    mT(R−r) ≤ E + mc/J ≤ (1+m/J)E.

Choose B>0 with mTB ≥ (1+m/J)E. Then r ≥ R−B and 0 ≤ y ≤ B.
In 312 one can use the smaller triangle with vertices (R−B,0),
(R,0),(R−B,B) by affine interpolation. See NetReserve.

## Using the donor deviation

Write b for transfer association, k for removal association, A,B_ADP,
C_ATP,D_rev,F for the first five rates. As in 311 put λ=J/(bp*),
ν=O/(ka*). Write D=U+C for the **negative** deviation of free
phosphorylated EnvZ. Replace the term λC²/2 in 312 by λD²/2. Then

    D' = F Y+(bp*+I−F)U−(br+m+bp*+I)D−bp*P.

The P D terms cancel. Complete the square in mP²/2+JPU. The negative
derivative of the new storage is at least mP²/2 plus

    [O+ν(N+O+m+ky)] H² + α(A+B_ADP+m) X²
    + [J+λ(I+m+br)] D² + [γ(F+J+m)−J²/(2m)] U² + β(C_ATP+D_rev+m) Y²
    − (αA+νky) XH − (αB_ADP+β C_ATP) XY − (βJ+λF) YD
    − [γJ+J+λ(I−F)] UD − [β(D_rev−J)+γF] UY.

It suffices that this form be positive semidefinite at **two points**
(R−B,0) and (R−B,B) for common real α,β,γ. Indeed the r coefficient
is now λbD² ≥ 0. Interpolate in y and use 312. The same five pivots
can be used. See NetDonor, NetDonorRow and NetDonorGlobal.

## One family for the examples of 312 and 313

Use the state (0.01,1,1,v,368.8,1,130,0.2), m=1, E=3.21+v and R=500.
Take rates (0.1,0.211,135.2+v,1,133.2+v,134.2/(368.8v),1,132.2,24/13,1,10).
Every 0<v≤0.30 gives global stability. B=160 works throughout. Use
(α,β,γ)=(400000,500,500). The price λ is constant. Freeze the transfer
association at its minimum (v=0.30), check the four endpoint forms
at v=0 and v=0.30 and y=0 and 160, then interpolate in v. This
uses v=0 only as a coefficient evaluation. The actual forms gain
132.2·340(1/v−1/0.30)D². See NetFast and NetFastGlobal.

For every 0<v≤0.05 the two old vertices (0,0) and (500,0) in 312–313
are incompatible for any weights. The origin forces β,γ≥0. Sum its
loss at (X,Y,U,C,H)=(0,1,1,2,0) and the second vertex loss at
(0,0,1,−1/2,0). The constant and both coefficients are negative.
NetFastOutside proves this separation for arbitrarily large transfer
association rates. The fraction stays 26.04% and h*/a*=20.
This is a constructed family with compensating variation in two other
rates and the EnvZ total, not a fixed-background perturbation experiment.
