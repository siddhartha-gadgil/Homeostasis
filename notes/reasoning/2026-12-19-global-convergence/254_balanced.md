# Joint cancellation and unrestricted donor occupancy

Use [247](247_mixed.md) notation, unmarked species at equilibrium.
R≥35E, 0.24R≤P≤0.30R, positive rates and growth are understood.

**Theorem.** If A≥D+F, n=CF/[B(D+F+m)]≥7 and h≤0.04a, there
is global asymptotic stability with uniform attraction on compact
sets. There is no donor test or direct bound on transfer rates.
The sensor conditions are model assumptions requiring validation.
In particular h≤0.04a follows from 0.30kR≤0.04Q by Qh=kay.
See `balanced_global` in `EnvZDrivenBalancedGlobal.lean`.

## An identity for all positive rates

Let Z and W be the mixed and residual rows in 247. Put

    s=m(U+P)/(wE),  b₀=(1−s)n,  δ=(O−b₀m+sw)/Q,
    L=W+(1−s)Z+(β−δ)h.

Here 0<s<1 by wG=Ft=m(U+P)+Oh. From the steady balances
b₀(A+m)−δky=sw. This and δQ=O−b₀m+sw give
δ[Q(A+m)+mky]=O(A+m)+swA>0. On the prescribed totals,

    L' = sθjb p(x)Δr − δk a(x)Δy − mΔ(U+P).

All three terms oppose a sufficiently large output displacement.
See `balanced_exists` in `EnvZDrivenBalanced.lean`. This identity
does not require the abundance, removal or nucleotide assumptions.

## Closing the comparison

Write X,T,Y,V,C₀,H for peaks of the absolute deviations of ADP stock,
ATP, donor, phosphorylated pool, transfer complex and removal complex.
Take d₀=max(X,E(V+C₀)/r). Suppose d₀>0. By parallel_stock,
Y≤3d₀, C₀≤4d₀. For A≥D+F the nucleotide contrast of 252 gives

    T≤Y+H,   (1+n)(X−H)≤2Y,
    |γΔt−nΔ(a+h)|≤T+nH.

Indeed |CΔ(a+h)−BΔt|≤BT+CH, nB=γC and γ≤1.
Also na≤t≤E. By h≤0.04a and y≥0.236R we have kR≤0.17Q.
At a complex peak QnH≤kR(6d₀)+knaV≤7kRd₀.
Thus nH≤1.2d₀, H≤0.18d₀ and X<d₀. Hence T≤3.18d₀.

The correction ΔL−ΔP+δΔh interpolates between the two terms

    (1−θ)ΔU+θjΔc+lΔt,    ΔU+γΔt−nΔ(a+h).

Each costs at most 7.4d₀, using the contrast in the second.
At an absolute peak of ΔL the identity gives |ΔP|≤4d₀,
since otherwise Δy and Δ(U+P) have its sign and Δr the opposite.
Therefore V≤18.8d₀+2δH. See `EnvZDrivenBalancedOutput.lean`.

Use 230 for O≤15m. Otherwise δE≤E+(E+0.30R)/15. Thus
E(V+C₀)≤(22.8E+0.36δE)d₀<rd₀ by r≥0.70R−E and R≥35E.
This contradicts the definition of d₀. At d₀=0 the complex peak
vanishes by its stationary equation and recovery finishes.

## Example

See `rich_family` and `rich_limit` in `EnvZDrivenBalancedFamily.lean`.
E=m=1, R=35, P=9.45, Ft=31, a=u², z=t=u, h=0.04u²,
c=0.4 and U=1−2u−1.04u² for 0<u≤0.01. The donor pool can
approach the entire sensor total with arbitrarily strong competition
and Oh>20. The example varies rates and does not establish a
physiological operating regime.
