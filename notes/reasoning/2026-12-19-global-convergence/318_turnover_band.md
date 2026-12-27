# Two unrestricted association rates in a turnover and abundance range

**Theorem.** Use the dilution time as time unit, dividing all kinetic
constants by m>0. Write the resulting rates as
(A,B,C_atp,D_rev,F,b,I,J,k,N,O). All are positive. Assume

    A≤0.1, B≤0.21, N+O≤11, 8≤O≤10,
    J=n≥30, n≤C_atp≤n+3, n≤F≤n+1, D_rev≤1, I≤1,
    R≥nE, E>0.

Then for every b,k>0 there is global asymptotic stability and uniform
attraction on compact sets of nonnegative starts at fixed parameters.
This includes 317. Theorem Wide.physical in NetPhysical uses the
normalization in NetRegime.Band and the result Wide.whole in NetWhole.
It allows the turnover time to become arbitrarily short relative to
dilution if the abundance ratio grows correspondingly.

**Prediction.** If 32≤n≤32.5, 35≤R/E≤35.2, B≥0.2 and bE≥20, then

    0.24 R ≤ y*+h* ≤ 0.30 R,   (2/3) k E a* ≤ h* ≤ (6/5) k E a*.

The bound uses normalized b,k. See NetPhysical.prediction and NetCells.
This example has the reported scale of OmpR excess and predicts a
stimulated fraction for every removal association rate, allowing h*/a*
arbitrarily large. Kinetic assumptions are constructed. Separate
measurements of abundance and phosphorylation do not establish them.

## Equilibrium and support

Use 317 notation, normalized growth 1. The inventory of 314 ensures
r≥5R/8 on stationary support, since nT≥2.8 and nE≤R (NetRegime).
Write q=bp*, u=ka*. At equilibrium, omitting stars,

    C_atp z=(D_rev+F+1)t,  Ft=(n+1)c+p,  bpr=(I+n+1)c,
    (A+1)a+h=Bz,  uy=(K+1)h,  y+(O+1)h=nc,  K=N+O.

Then t≥c and z≥0.9t so E≥2.9c. Hence r≥5R/8 and q≤3/5.
If nu≥8, then y≤1.5nh and c≤2h. Since nz≤1.1[(n+1)c+p]
and c≤0.42z this forces (n+2)c≤p, whence bR≤2. See NetBudget
and NetRatio.

For the prediction, z≥13t/14 and 1.1(a+h)≥0.2z give the upper
bound. Thus r≥23E, so 460p≤34.5c. Combine 32(t−c)≤c+p and
32z≤35t with E=a+h+z+t+p+c, h≤a+h≤0.21z and y+h≥nc−10h
to get the lower bound. Now 8E≤y≤10.8E and 9h≤uy≤12h give the ratio.

## Quadratic estimates

As in 317 use X,Y,U for the cumulative deviations, H for the deviation
of free ADP-bound EnvZ, C for transfer complex and P for total OmpR-P.
Put L=U+C (minus donor deviation), g=br, s=ky at the current state.
The rows (NetRaw) are

    X' = BY−(1+B)X−AH,  Y' = C_atp(X−Y)+D_rev(U−Y)+nC−Y,
    U' = F(Y−U)+nC−U,     P' = nC−OX+OH−P,
    H' = BY+(K−B+u)X−(K+1+A+u+s)H−uP,
    C' = −gL−q(P+C)−(I+n+1)C.

Use the following inequalities from completing squares (NetResidual,
NetDrive). For the third use g/n≥15/8.

    YY'/n ≤ Y(X−Y+C)+X²/20+U²/60,
    UU'/n ≤ U(Y−U+C)+Y²/60,
    LL'/n ≤ L(Y−U)−15L²/8−q(P/n)L+Y²/60+U²/30.

For example in the last row the excess numerator with f=F−n is
fL(Y−U)+(q+I)LU−(1+q+I)L². It is at most Y²/2+U² by
0≤f≤1 and 0≤q+I≤2.

### nu≤8

Put W=P/n. Use half the sum

    W²+αX²+(βY²+γU²+3M²)/n+H²/25.

Use (α,β,γ,M)=(8,2,3/2,C) for bR≤3n, so 0≤g/n≤3.
Otherwise use (11,3,3,L), since g/n≥15/8. The contribution from
W,X,H plus W²/8 is bounded above by

    WC−W²/2+(1/4+α²/90−α)X²+(.0525α+.002)Y².

Indeed the WX and WH coefficients have absolute value ≤1/3. Use
W² budgets 1/8 and 1/4 and bound uXH/25 by .006(X²+H²).
The H² loss before these costs is at least 9/25. The remaining
couplings satisfy

    B X(Y−X) ≤ .0525 Y²,
    [(K−B)/25−αA] XH+(B/25) YH ≤ (α²/90)X²+.002Y²+.24H².

The XH coefficient has absolute value at most α/10. Allocate .23H²
to XH and .01H² to YH. See NetWidth and NetRemainder.

In the C case use CC'/n≤−(g/n)CL−qWC−C². Bound (1−3q)WC
by (W²+C²)/2. In the L case use the third estimate above and
(1−3q)WL−WU≤W²/2+L²+U². In each case the remaining form is
nonpositive by completing squares in X,M,U and retaining Y.
For C check g/n at 0 and 3 and interpolate. NetPanel and NetNormal
check these forms exactly.

### nu≥8

Here g≤2. Put w=min(150,O/u), j=wu. Use half of

    P²+1400X²+500(Y²+U²)/n+2nC²+wH².

Let t=0 if w=O/u, otherwise t=100. The terms containing P apart
from −P² are bounded by 7P²/8+(nC)²/2+200X²+tH² using
|1−2q|≤1, O≤10 and 0≤O−j≤10. Use
500YC+(500−2ng)UC ≤ 1.5(nC)²+95(Y²+U²) since both
coefficients have absolute value at most 50n/3.

To bound the H terms put m₀=wK+j and l=w(K−B)+j−1400A.
Then 8≤m₀≤1660 and −132≤l≤m₀ (if j<O, w=150).
Thus l²≤2200m₀ and

    lXH+wBYH ≤ 550X²+5Y²+(w(K+1+A)+j−t)H²,

using BYH≤H²/3+Y²/30 and w/3≤w−t. Dropping the s loss
and using BX(Y−X)≤.0525Y² leaves the negative derivative less
P²/8 bounded below by

    625X²+395U²+316.5Y²−500XY−500UY ≥ 0.

Complete squares in X,U (NetPetite, NetSpare). In all cases
stationarity forces zero mean square pooled deviation, contradicting
failure by 312. See NetZone and NetWhole.
