# High competition without a restriction on the ADP fraction

Use [267](267_scarce.md) notation with positive rates and growth.
Assume R≥35E and 0.24R≤P≤0.30R at a positive equilibrium.

**Theorem.** Global asymptotic stability from every nonnegative
start with uniform attraction on compact sets follows when

    100h≤a,    na≥300E.

There is no separate limit on a/E or the donor share of G=z+t+p+c.
The earlier theorem permits the weaker na≥100E when 5a≤E.
To check the two tests without measuring the sensor partition it suffices
to have, with L=A+m and g(r)=Jbr/(br+I+J+m),

    100k(0.30R)≤N+O+m,
    303[1/n+L/f+L/(m+g(0.67R))]≤1.

Indeed h≤0.01a by the removal balance, r≥0.67R and
f(z+t)=(m+g(r))(p+c)=Ft=n(La+mh)≤1.01naL. Sum the
bounds on a+h, z+t and p+c. The kinetic test concerns fast
production and transfer relative to ADP release plus dilution.
The comparisons are sufficient model conditions without joint
experimental confirmation.

## Proof

Use 230 if O≤15m. Otherwise n≥300, so 266 gives X≤EB for
B=(V+C₀)/r. The estimates of 267 through the lower bound
a(u)≥0.73a remain valid without 5a≤E. In particular H≤0.064aB.
We improve the estimate on X by keeping the fraction G/E.

By 258, nG(u)≤1.254(1+n)G so p(u)≤1.26G. Apply the energy
estimate again with F₀=max(X,1.26GB) to obtain Y≤2F₀ and
C₀,T≤3F₀. Thus K≤8F₀ in 266. Still use the original EB
radius in E(3EB+C₀+2J₀)≤0.55rEB. With W=w+nL the signed
peak comparison now gives

    WE(nX−16F₀) ≤ n[EnAH+0.55w·1.26G·EB].

From wG=n(La+mh), wE≤W(a+h) and EnA≤1.02WG, since
WG=n(LE−Ah). It follows that

    E(nX−16F₀) ≤ 0.766naGB.

If F₀=1.26GB use na≥300E. If F₀=X use n≥300.
In both cases EX≤0.85aGB. Thus c=0.85a/E satisfies

    X≤cGB,    X+H≤(1.02−c)aB.

For B>0 repeat the residual peak argument of 267. Each correction
costs at most 2.814EB since H≤0.064EB. At the peak,
εΔP≥(r−8.628E)B, εΔr≤0, εΔy≥1.4yB and
εΔ(U+P)>c(U+P)B since c≤1. Now

    εΔ(ay) ≥ [0.73·1.4−(1.02−c)]ayB ≥ cayB.

The same flux contradiction applies with c in place of 0.2.
Hence B=0 and recovery finishes.

## Example

At E=m=1 and R=35 take (a,z,t,p,r,c,y,h)=(.5,.096,.1,.1,25.35,.2,9.446,.004).
The constructed rates in partition_example have A=1, Ft=1500,
n>1000, f,g>4000, and satisfy both kinetic comparisons.
This places half the sensor in the free ADP form at P=0.27R.

* [shared_output](../../../LeanTheory/Design/EnvZDrivenScarce.lean)
* [partition_stock, partition_global, partition_test and partition_example](../../../LeanTheory/Design/EnvZDrivenPartition.lean)
