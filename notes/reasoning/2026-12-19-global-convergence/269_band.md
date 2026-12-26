# All competition ratios with a single removal test

Assume positive rates, growth and totals, R≥35E, and equilibrium
0.24R≤P≤0.30R. Use [268](268_partition.md) notation.

**Theorem.** If 400h≤a, the positive equilibrium is globally
asymptotically stable with attraction uniform on compact sets of
nonnegative initial conditions. It suffices to have 120kR≤N+O+m.
Indeed Qh=kay and y≤0.30R. This leaves no separate comparison of
release, ATP production, transfer, competition or sensor partition.

The occupancy condition concerns the removal complex relative to
uncomplexed ADP-bound sensor. Binding studies disagree on the effect
of phosphorylation ([Mattison and Kenney](https://doi.org/10.1074/jbc.M111128200),
[Yoshida et al.](https://pubmed.ncbi.nlm.nih.gov/12453215/)). Neither
establishes the 1/400 occupancy comparison. Rapid catalytic exit can
also keep occupancy small even with substantial flux.

## Proof

By 230, 260, 262 and 263 it suffices to treat O≥15m, A≤D+F,
g≥A and n≥7. Put B=(V+C₀)/r. As in 263, X≤EB by the fast
stock estimate. Thus Y≤2EB and T,C₀≤3EB. As in 267 B≤1.2.

If E≤5.1a then X−H≤5.1aB. Otherwise G≥0.8E, so
4wE≤5.1n(A+m)a by wG=n[(A+m)a+mh]. By 265 this again gives
X−H≤5.1aB. The removal gain of 260 now satisfies kR≤0.0106Q
by y≥0.236R. Thus H≤0.0106(5.1+0.76)aB≤0.064aB.

Suppose B>0. Let u maximize absolute residual displacement |ΔW|
with sign ε. As in 268 the correction costs at most 2.814EB, so
εΔW(u)≥(r−5.814E)B, εΔP(u)≥(r−8.628E)B and εΔy(u)≥1.4yB.

**New comparison.** Recall the balance L=W+(1−s)Z+(β−δ)h,
with Z the mixed observable. At a maximum v of εL the stationary
balance gives |ΔP(v)|≤3EB. The correction from L−(1−s)Z to
P costs at most 2.75EB+δH. Hence

    (1−s)ε[Z(v)−Z(u)] ≥ (r−11.628E−0.128δE)B ≥ 11.5EB

by δE≤E+(E+0.30R)/15. Drop the factor 1−s. Take z=v for
negative sign and a maximum of Z for positive sign. In the latter
case choose the maximum from 258 with a(z)+h(z)≥0.83a.

Write d=−εΔ(a+h)(u). The mixed correction K of 266 costs at most
5.75EB, so nd≤|ΔZ(z)|−K. The gap has paid for both corrections.
Now p(x)≤1.44G by 258 and n≥7. Apply 266's signed mixed bound at z
and its 55 percent estimate. With J₀=w+n(A+m),

    J₀ E d ≤ EnAH+0.55w·1.44G·EB.

As in 268, wE≤J₀(a+h) and EnA≤1.02J₀G. Therefore Ed≤0.9aGB.
For c=0.9a/E this yields d≤cGB and d+H≤(1.02−c)aB.

If ε=1 and B≤0.1, then d≤0.09a. For ε=1 and B≥0.1 the gap
Z(z)−Z(u)≥E implies a(u)+h(u)≥a(z)+h(z) since 0≤Z+n(a+h)≤E.
Either way a(u)≥0.73a by h(u)≤h+H≤0.087a. For ε=−1, if
a(u)<0.73a then εΔ(ay)≥a εΔy follows from y(u)≥0. Otherwise
use the same lower bound on a(u) as for positive sign.
Thus εΔ(ay)≥cayB and the residual contradiction of 268 applies.
All bounds needed on the stock concern its adverse direction at u.

## Example

At E=m=1, R=35 take (a,z,t,p,r,c,y,h)=(.5,.099,.1,.1,25.35,.2,9.449,.001).
The constructed rates in band_example have n=20, A=1, f>90,
g>60, and Oh=10.27 compared with m(U+P)=9.75. Both the
occupancy and kinetic tests pass despite substantial removal flux.

* [Signed comparisons](../../../LeanTheory/Design/EnvZDrivenCoincident.lean)
* [band_global, band_test and band_example](../../../LeanTheory/Design/EnvZDrivenBandGlobal.lean)
