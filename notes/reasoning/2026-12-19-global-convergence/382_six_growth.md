# Uniform stability for slow transfer at positive growth

With all rates and totals positive, put

    η = min(J,b(E+R)J/(I+J)),    Q = m+(F+m)C/(D+F+m).

For m>0 the positive equilibrium is globally asymptotically stable if

    η [2mB+Q(A+2m)] ≤ m²B.

This is [six_global](lean/NetSlowCoreSixGlobal.lean). It includes every
nonnegative start and uniform attraction on compact sets at fixed
parameters. The criterion is independent of removal kinetics. Rapid
phosphotransfer catalysis is allowed when binding is sufficiently weak
at the specified dosage.

## Uniformity

Let g,b₀,p,r,f bound 1/m, 1/B, A/B, C/D, F/m from above. Then it suffices
that

    η [2g+(1+(f+1)r)(pg+2b₀)] ≤ 1.

Indeed Q/m ≤ 1+(f+1)r. See [six_uniform](lean/NetSlowCoreSixUniform.lean).
This covers the entire case of [123](123_uniform_slow.md) with growth
bounded away from zero. It needs neither a lower bound on D nor any bound
on removal. The cutoff deteriorates as the growth floor vanishes.
For A=B=C=D=F=m=1 the first test gives η ≤ 1/7. This illustrates a
sufficient inequality, without claiming a physiological calibration.

## Proof

Adjoin the equilibrium to a compact invariant core. At a maximum of c
use the transfer equation and p≤E, r≤R to get Jc≤ηE. At a maximum of
y+h the balance gives m(y+h)≤Jc≤ηE throughout the core
([six_output](lean/NetSlowCoreSixOutput.lean)). In particular mh*≤ηE.

At equilibrium,

    Bz* = (A+m)a*+mh*,    mE ≤ m(a*+h*)+Qz*.

If ma*<ηE, then mBz*≤(A+2m)ηE. Substitution contradicts the criterion.
Thus y≤a* throughout. This comparison limits the influence of sensor
deviations on the binding flux of phosphorylated regulator.

Let M be the largest absolute deviation of the six coordinates

    h, a+h, a+h+z, a+h+z+t, y+h, y.

Write their deviations as H,x,L,X,U,Y and denote the transfer flux
deviation by j. By [381](381_pool_growth.md), |j|≤ηM. With s=∂+m,

    sH = ky*(x-H)+ka(U-H)−(N+O)H,
    sx = A(H-x)+B(L-x),
    sL = C(x-L)+D(X-L)+j,
    sX = F(L-X)+j,
    sU = O(Y-U)+j,
    sY = (N+ky)(U-Y)+ky(−x-Y)−k(a*−y)Y+j.

The two binding rows use different exact expansions of the same product
difference. At an absolute maximum the ordinary derivative is zero
([six_peak](lean/NetSlowCoreSixPeak.lean)). After multiplication by
the sign of the maximizing coordinate all terms other than j on the
right are nonpositive, including the comparison with −x in the last
row ([six_inward](lean/NetSlowCoreSixInward.lean)). Thus mM≤ηM.
The criterion implies η<m, so M=0. The transfer estimate also gives
zero deviation of c, and conservation determines the two remaining
species ([six_collapse](lean/NetSlowCoreSixCollapse.lean)).
