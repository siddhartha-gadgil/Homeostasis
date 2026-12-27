# 361. Slow phosphate delivery and projection onto a single coordinate

Write A,B,C,D,F,b,U,J,k,N,O for the eleven rates in order, E,R for
the totals (R is I in the paper), m for dilution, Y for the set point.
Define

    η = min(J, b(E+R)J/(U+J))
    P = min(J min(E,R), bERJ/(U+J)).

[Theorem](lean/NetSlowCoreGlobal.lean). Fix L>0. For positive rates and
totals with U+J≥L, η<ε and kP<ε, the positive equilibrium is globally
asymptotically stable with uniform attraction on compact sets for each
fixed parameter choice. For m>0 allow every nonnegative start. For m=0
require R>Y and the prescribed class excluding the absorbing state
p=E, y=R. The explicit ε below depends only on L and
[seven rates](lean/NetSlowCoreSeven.lean) A,B,C,D,F,N,O. Its positive
minimum on any [compact positive box](lean/NetSlowCoreBox.lean) works
throughout. Since P≤η min(E,R), for any M>0 bounding k min(E,R) it
[suffices](lean/NetSlowCoreUniform.lean) to have η<min(ε,ε/M).

This separates association from productive transfer. With U≥L, arbitrarily
fast binding b is allowed when J is sufficiently small and k times the
smaller pool is bounded. For fixed binding and pools, rapid dissociation
also works. The product test in [360](360_binding_product.md) can fail in
these regimes. This certifies stability in part of the regime studied in
[69](69_slow_area.md). The informal convergence argument in
[123](123_uniform_slow.md) allows more general parameters, including
vanishing exit rates. The present proof gives conservative explicit
bounds and no common relaxation rate.

## Low supply

Use the compact invariant sets of the earlier stability criterion. Write
the species as a,z,t,p,r,c,y,h, X=(a,z,t,h), Z=sum X=E−p−c, u=y+h.
At a maximum of c its equation and c≤min(E,R) give j=Jc≤P everywhere.
The constrained integrator minimum estimate gives y≤Y+L₀Z with
L₀=1+CF/[B(D+F)]+O/(N+O).

For V=T+g, w=V+d, W=w+f set S=wa+Vz+Tt+Wh. Choose

    (N+O)f−Nv=1, Ad=1+kH(f−v), Cg=1+Bd, FT=1+Dg.

The [balance](lean/NetSlowCoreLoad.lean) reads

    (S+vy)' = VmE+(V+v)j−Z−ka(f−v)(H−y)−m(S+vy).

Suppose kmE,kP≤1. First take v=f=1/O. At a maximum of S+fy,
Z≤VmE+(V+f)P. Hence everywhere
[y≤H](lean/NetSlowCoreCeiling.lean) for H=Y+(W+fL₀)(2V+f)/(kf).
Recompute the weights with this H and v=0. The maximum of S gives
[wa≤WV(mE+P)](lean/NetSlowCoreLow.lean). Set

    q=min(L/2,1/(2W)), λ=min(T,qT/(4O)),
    ρ=min(1,qλ/(4V+8λ),qλw/[2(2w+f)W(2V)]).

For η,kmE,kP≤ρ this gives 2(2w+f)ka≤qλ.
For two points let D_X be the weighted absolute difference in X with
weights of S. Set s=λJ/(2η), D=max(D_X,s|Δc|). Maximize
D²−(λΔu)² on pairs. At a positive maximum use complete trajectories
through the two points and a signed linear support of the active norm
branch. Its square touches D² from below even at zero components.

Write ∂ for time differentiation plus m on linear differences.
The [estimates](lean/NetSlowCoreForces.lean) are as follows.

* λ|∂Δu|≤λ(J|Δc|+O|Δh|)≤qD/2.
* When D_X is active, applying ∂ to its support gives at most
  −‖ΔX‖₁+VJ|Δc|+(2w+f)ka₁|Δu|≤−qD. Expand
  Δ(ay)=y₂Δa+a₁(Δu−Δh) and use D_X≤W‖ΔX‖₁ and 2VJ≤qs.
* Otherwise B'=b(r₁+p₂) gives
  ∂Δc=−(U+J+B')Δc−br₁ sum ΔX−bp₂Δu. The last two terms cost
  at most sB'D/λ after weighting. Either s≤λ or
  2sb(E+R)≤λ(U+J), so the support again gives at most −qD.

Half the derivative of the supported difference of squares is at most
−qD²/2−m(D²−(λΔu)²)<0, impossible. Thus
[D≤λ|Δu|](lean/NetSlowCoreProjection.lean). Conservation makes every
coordinate Lipschitz in u on the invariant set. At either extremum of u
the derivative along a complete path vanishes, hence so do all species
derivatives. Uniqueness identifies the two extrema and the
[set is a singleton](lean/NetSlowCoreCollapse.lean).

## High supply and common cutoff

For kmE≥ρ put j₀=O/(2N), D₁=(1+j₀)(1/j₀+2/O),
q₁=min(1,Bρ/[(B+C+1)(A+1+D₁)]). The extrema estimates of 360 with
flux bound P give ka+m≥q₁ for kP≤q₁, and (ka*+m)y*≤(1+N/O)P
at equilibrium. Now take d=2/A, g=(1+Bd)/C, T=(1+Dg)/F, V=T+g,
w=V+d, f=[1+(2N+O)w+N]/O, K=w+f+1.

Let M₀ maximize the unweighted absolute deviation of (a,z,t,y,h) from
equilibrium. At a peak of |Δc| its equation gives
(U+J+m+B')|Δc|≤B'M₀, hence [J|Δc|≤ηM₀](lean/NetSlowCorePeak.lean).
At a maximum of the deviation weighted by (w,V,T,K,f), write D₀ for the
unweighted deviation there. For ky*(2f+1)≤1 the
[column bounds](lean/NetSlowCoreFive.lean) give
0≤−q₁D₀+(V+K)ηM₀. Since min(T,f)M₀≤KD₀, the
[high supply argument](lean/NetSlowCoreHigh.lean) forces M₀=0, then
constant c and all remaining coordinates, with the common cutoff

    ε=min(ρ,q₁/[(1+N/O)(2f+1)],q₁ min(T,f)/[K(V+K)]).
