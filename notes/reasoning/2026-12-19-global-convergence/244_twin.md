# 244. A concentration-only global convergence theorem

Use arbitrary positive kinetics, growth m and totals E,R. Write
S=z+t, U=p+c, P=y+h, X=a+h, L=h+2U at the positive equilibrium.
Here a is free ADP-bound EnvZ, z free EnvZ, t ATP-bound sensor,
p phosphorylated sensor, c the transfer complex, y free OmpR-P
and h the removal complex. The free unphosphorylated regulator is r.

**Theorem (pools_global).** Global asymptotic stability and
compact-uniform attraction from all nonnegative starts follow from

    R≥35E,    P≤0.30R,    60L≤S,    8RL≤aP.

**Corollary (stimulated_pools).** For R≥35E and 0.24R≤P≤0.30R
it suffices that 60L≤S and 34L≤a.

All hypotheses concern equilibrium concentrations. This removes
the last kinetic and flux alternatives of [243](243_release.md).
The first two comparisons in the corollary have separate experimental
motivations. The other two require small pools of phosphorylated donor
and removal complex, with no joint experimental verification. They
permit any split between free and ATP-bound sensor within S. They
are stringent sufficient conditions. Rates and growth still determine
the equilibrium. The result does not address zero growth.

## The remaining case

Use the notation of 243. Only A≤D+F, Oh≥mR/4 and αa>0.24R
remain. By the signed ceiling on every compact complete core,
X(v)≤1.2a and h(v)≤0.15a. It suffices to obtain r(v)≥r/2 there.
Below unmarked concentrations are steady. Define

    d=D+F+m,   γ=F/d,   f=CF/(C+d),   n=Cγ/B,
    Q=N+O+m,   δ=(O−nm)/Q.

The steady identities give Ft=fS=n[(A+m)a+mh] and
αa≤na+t. Hence na≥7E. Also h≤0.04a and
Ft=m(P+U)+Oh≤m(0.30R+E)+Oh, giving nmh≤0.04Ft≤Oh.
Thus 0≤δ≤1.

## Compare two maxima

Use the following functions of the instantaneous concentrations,
with transfer association rate b and transfer dissociation I,

    H=U+P+γt−nX−δh,
    Z=0.02(U−jc)+λt−nX,
    j=J/(br+I+J+m),   λ=γ−0.98F/(C+d).

Here j uses steady r. Both j and λ lie in [0,1]. The first balance is

    H'=[n(A+m)−δk y(v)]a(v)−m[U(v)+P(v)].

At a maximum v of H one has y(v)≤0.4R. Otherwise y(v)>y,
and comparison with the equilibrium identity and a(v)≤1.2a gives
y(v)≤1.2(U+P)≤1.2(E+0.30R)<0.4R. Now
y(w)≤H(w)−Z(w)≤y(w)+E at every w. At a maximum w of Z,
H(w)−Z(w)≤H(v)−Z(v), giving y(w)≤0.4R+E and r(w)≥r/2.

Set g=jbr. At equilibrium (m+g)U=fS so m+g≥120f.
At w the transfer loss in Z is

    0.02[(m+jb r(w))p(w)+(m+g)c(w)] ≥ 0.01(m+g)U(w).

The coefficients of z(w) and t(w) are both −0.98f. Thus Z'=0 gives

    0.98 f(E−X(w)) ≤ n(A+m)X(w).

Together with n(A+m)a≤fS and E=a+h+S+U this gives both
X(w)≥0.98a and E−X(w)≤1.05S. At every x on the core,

    n(X(w)−X(x)) ≤ E−X(w)

by maximality and the coefficient bounds in Z. Using na≥7E gives
X(x)≥0.83a and E−X(x)≤1.2S. In particular a(x)≥0.68a.

## Return to free regulator

At a maximum of t use the ATP equation and E−X(x)≤1.2S to
obtain t(x)≤1.2t throughout the core. At a maximum v of
U+P−(O/Q)h,

    Ft(v)=m[U(v)+P(v)]+(O/Q)k a(v)y(v).

Since U≤0.01P and (O/Q)kay=Oh, the bounds on a(v),t(v) imply
y(v)≤1.8P. Hence R−r(x)≤1.8P+2E and r(x)≥r/2. Apply
relative_of_floor from [242](242_relative.md).

## Separation at fixed concentrations

For E=1, R=35 and any 0<m≤0.001 take

    (a,z,t,p,r,c,y,h)=(0.6,0.198,0.2,0.0005,25.5495,0.0005,9.449,0.001).

The positive rates twinRates give P=0.27R, Oh=1 and mαa>0.49.
Every one of the five rate and flux alternatives in 243 fails.
The rates change with m, including A=m. This separates the criteria
at a single concentration vector, without asserting a cellular fit.

## Lean

* [load_eq, high_speed, high_limit and twin_peak](../../../LeanTheory/Design/EnvZDrivenTwin.lean)
* [low_speed, partition_bound and twin_stock](../../../LeanTheory/Design/EnvZDrivenTwinStock.lean)
* [twin_floor and pools_global](../../../LeanTheory/Design/EnvZDrivenTwinFloor.lean)
* [stimulated_pools, twin_family and twin_unbounded](../../../LeanTheory/Design/EnvZDrivenTwinFamily.lean)
