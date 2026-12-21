# 246. Exact transfer gain and sixfold relaxation of the donor comparison

Use the notation of [245](245_donor.md).

**Theorem (cascade_global).** For arbitrary positive rates and growth,
global asymptotic stability with compact-uniform attraction holds under

    R≥35E, P≤0.30R, 20U≤S, 8RL≤aP.

**Corollary (stimulated_cascade).** For R≥35E and 0.24R≤P≤0.30R
the sensor tests 20U≤S and 34L≤a suffice. No joint empirical
verification of these conditions is assumed. The permitted donor
pool relative to free plus ATP-bound sensor rises from 1/120 to 1/20.
This does not imply that five percent of all EnvZ can be donor.

## Exact gain

Write l=br+I+J+m, g=Jbr/l for steady r. Choose nonnegative α,β with
sum br+I+J and product Jbr. The discriminant is nonnegative by
(br+J)²≥4brJ. With u=ΔU and Z=αu−JΔc, at a state x,

    u'=−(m+α)u+Z+FΔt,
    Z'=−(m+β)Z+αFΔt−Jb p(x)Δr.

Take absolute maxima on the core. Since (m+α)(m+β)=l(m+g),

    (m+g)Y≤FT+gW,   W=(U+Y)min(V+C,0.58r)/r,

where Y,T,V,C are peak deviations of U,t,P,c. This uses r(x)≥0.42r,
R≤1.43r and p(x)≤U+Y. Compared with free_input the factor 5/3
is gone. The calculation uses the exact nonlinear input.

## Feedback

Retain the attenuation estimate of 245 and take B=max(H/h,2.1V/P).
The totals and 8RL≤aP give 280L≤P, 1000U≤r and R≤1.43r.
Then C≤Y+W and

    W≤0.205UB+0.001C+0.58Y,   Y≤(U/S)(X+Y)+W.

If Y>UB then (U/S)(X+Y)≤0.19Y, a contradiction. Thus Y≤UB,
X+Y≤0.19SB. Replace 0.065 by 0.19 in the compensated balance of
245 to get 2.1V<PB for positive radius. Finish as there.

## Floor

The two maxima argument of 244 still gives r(w)≥r/2. Use weight
0.091 in place of 0.02 and 0.909 in place of 0.98. Now
0.0455(m+g)≥0.91f. At w obtain X(w)≥0.909a and E−X(w)≤1.145S
using 0.909·1.145>1.04. On the core X(x)≥0.766a,
E−X(x)≤1.31S, a(x)≥0.616a. The ATP maximum gives t(x)≤1.31t,
so the compensated maximum gives y(v)≤2.15P since
0.616·2.15>1.31·1.01. Hence R−r(x)≤2.15P+2E and r(x)≥0.42r
using r≤R−P. All other floor cases give the stronger r/2.

## Example and formalization

For E=m=1, R=35 take (a,z,t,p,r,c,y,h) =
(0.938,0.02,0.02,0.001,25.549,0.001,9.43,0.02).
The positive rates cascadeRates give P=0.27R, Oh=20, S=20U.
The example violates both earlier comparisons with S.

* [transfer_roots, cascade_gain, cascade_split](../../../LeanTheory/Design/EnvZDrivenCascade.lean)
* [relative_stock and relative_global](../../../LeanTheory/Design/EnvZDrivenRelative.lean)
* [attenuated_floor](../../../LeanTheory/Design/EnvZDrivenRelativePools.lean)
* [twin_peak](../../../LeanTheory/Design/EnvZDrivenTwin.lean)
* [low_speed, partition_bound, twin_stock](../../../LeanTheory/Design/EnvZDrivenTwinStock.lean)
* [twin_floor and cascade_global](../../../LeanTheory/Design/EnvZDrivenTwinFloor.lean)
* [stimulated_cascade and cascade_example](../../../LeanTheory/Design/EnvZDrivenCascadeExample.lean)

**Alternative (stimulated_exchange).** For the stimulated band keep
34L≤a and replace 20U≤S by F≤6.8A. If S≤20U then 6.8t≤2a.
Steady nucleotide balances give (A+m)αa≤(F+m)t, where α here
denotes the competition ratio of 230. Thus α≤2 and the catalytic
criterion applies. This trades a pool measurement for a kinetic
assumption, without claiming the latter has been measured.
See [stimulated_exchange](../../../LeanTheory/Design/EnvZDrivenExchange.lean).
