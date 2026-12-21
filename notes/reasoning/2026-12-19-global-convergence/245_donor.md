# 245. Removing the comparison of the removal complex with free plus ATP-bound EnvZ

Use the notation of [244](244_twin.md). In particular S=z+t, U=p+c,
P=y+h, L=h+2U and a is uncomplexed ADP-bound EnvZ at equilibrium.

**Theorem (donor_global).** For positive rates, growth and totals,
global asymptotic stability with compact-uniform attraction holds if

    R≥35E,    P≤0.30R,    120U≤S,    8RL≤aP.

**Corollary (stimulated_donor).** For R≥35E and 0.24R≤P≤0.30R
it suffices to verify 120U≤S and 34L≤a.

The two sensor tests are still hypotheses without joint experimental
verification. The donor comparison now concerns the phosphorylation
arm alone. An arbitrarily small free plus ATP-bound pool relative to
removal complex is allowed. The ADP comparison still limits sequestration.

## Attenuation and feedback

Write X,T,Y,V,H for peak absolute deviations of a+h,t,U,P,h on a
compact complete core. In either nucleotide ordering,

    (a+S)(X−2Y) ≤ S H.

For A≤D+F use nucleotide_full and Bz≥(A+m)a. For A≥D+F let
d=m+D+F, W=(m+A)(C+d)+Bd. The stationary contrast CΔ(a+h)−BΔt
and the ATP peak imply W(T−Y)≤AC H, hence W(X−2Y)≤A(C+d)H
by the ADP peak. Use dS=(C+d)z and Bz≥(A+m)a.

With r(x)≥r/2 on the core, use the estimates of [242](242_relative.md)
with radius b=max(H/h,2.5V/P) and q=U/S. Since h≤0.04a,
X≤0.04Sb+2Y. If Y>Ub then q(X+Y)≤0.065Y. Writing Jc' for the
peak transfer complex deviation (without its rate), the perturbation
term W' of bounded_split satisfies

    W'≤0.4Ub+0.02Jc'+q(X+Y),    Jc'≤Y+W',
    3Y≤5(q(X+Y)+W').

This contradicts Y>Ub. Thus X+Y≤0.065Sb and FT≤0.065Ftb.
Also X≤Lb. For β=O/(N+O), b₀=βka the compensated balance gives

    (m+b₀)V ≤ [0.065Ft+(2βkR+2m+4b₀)L]b.

Use Ft=m(P+U)+Oh, Oh≤b₀y, 280L≤P and 8RL≤aP. For positive
radius this gives 2.5V<Pb. The removal peak excludes H=hb as in 242.

## Core floor

In the modest flux case use 20h≤a+S. In the two-maximum argument
of 244 replace 1.05S by 1.08S. Indeed E−X(w)>1.08S implies
X(w)≤1.04a for the actual stock X(w)=a(w)+h(w). This contradicts
0.98f(E−X(w))≤n(A+m)X(w)≤1.04fS. The resulting bounds are
E−X(x)≤1.24S and t(x)≤1.24t. Use 1.85P at the compensated
maximum since 0.68·1.85>1.24·1.01 and 1.85·0.30+2/35<0.65.
The other floor arguments are unchanged.

## Strict enlargement

For 0<u≤0.0001 use E=m=1, R=35 and

    (a,z,t,p,r,c,y,h)=(0.98−242u,120u,120u,u,25.55−u,u,9.43,0.02).

The rates donorRates give P=0.27R, Oh=20 and S=120U. The ratio
h/S exceeds any prescribed bound for suitable u. Rates vary with u.

## Lean

* [attenuate](../../../LeanTheory/Design/EnvZDrivenAttenuation.lean)
* [brake_input](../../../LeanTheory/Design/EnvZDrivenBrake.lean)
* [relative_stock and relative_global](../../../LeanTheory/Design/EnvZDrivenRelative.lean)
* [attenuated_floor](../../../LeanTheory/Design/EnvZDrivenRelativePools.lean)
* [partition_bound and twin_stock](../../../LeanTheory/Design/EnvZDrivenTwinStock.lean)
* [twin_floor and donor_global](../../../LeanTheory/Design/EnvZDrivenTwinFloor.lean)
* [stimulated_donor, donor_family and donor_unbounded](../../../LeanTheory/Design/EnvZDrivenDonorFamily.lean)
