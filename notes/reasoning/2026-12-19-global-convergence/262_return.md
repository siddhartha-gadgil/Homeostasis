# Transfer without a nucleotide competition condition

Keep the positive rates and growth and the abundance and output range
R≥35E, 0.24R≤P≤0.30R. Use the notation of [261](261_donor_exit.md).

**Theorem.** Global asymptotic stability including uniform attraction
on compact sets of nonnegative starts follows from

    16h≤a,     g≤A.

One may instead assume 16k(0.30R)≤Q and J≤A. This last comparison
involves just two unimolecular rates, catalytic exit from the transfer
complex and dissociation of ADP from EnvZ. No explicit comparison
involves the rate of ATP capture or the rate of autophosphorylation.
The occupancy and transfer hypotheses need experimental validation.
The separate experiments motivating the abundance and output ranges
do not establish the joint conditions.

## Proof

Use 260 for A≥D+F, and 230 for O≤15m or α≤2. Otherwise 8m≤F
by steady phosphate supply, giving n≥1.75. Write K=br+I+J+m,
L=A+m. The balances in 261 give na≤p+c, hence (1+n)a≤E.
Use the radius d₀ and peaks of 260, so Y≤2d₀ and T,C₀≤3d₀.
As in 261, JC₀≤3gd₀. The key estimate in both cases is

    (1+n)(X−H) ≤ 2d₀.

### Slow transfer

Choose positive roots ρ,σ with sum C+D+F and product CF.
For v=ρu+FΔt, where u=Δ(p+c),

    u'=−(m+ρ)u+v−JΔc,
    v'=−(m+σ)v−ρJΔc−FCΔ(a+h).

Taking absolute peaks gives (m+f)Y≤JC₀+fX, since
(m+ρ)(m+σ)=(C+D+F+m)(m+f). The slow nucleotide comparison
and nBz=f(z+t) now give, at all transfer rates,

    nL(X−H) ≤ f(Y−X) ≤ JC₀.

For g≤0.4A this gives n(X−H)≤1.2d₀, sufficient since n≥1.75.

### Comparable transfer

Suppose 0.4A≤g≤A. Choose a coefficient p₀>0 to satisfy

    p₀br≤A,   r₀=J−p₀(K−L)≥0,   3r₀br≤(p₀br+2m)K.

If Jbr≤A(K−L), take J/(K−L). Otherwise take A/(br).
The last inequality then follows from 3AL≤(4A−3g+2m)K,
using K≥4g and 0.4A≤g≤A.

With λ,Z,e as in 261, put W=Z+λu and W₀=W−λp₀Δc. Then

    W₀' = −LW₀ + λ[(A−p₀br)u−r₀Δc−p₀br e]−nAΔh,
    p₀ W' = −(p₀L+J)W + JW₀ + p₀λAu − p₀nAΔh.

Here r₀C₀≤(p₀br+2m)d₀ from KC₀≤3br d₀. Thus at an
absolute peak of W₀ we obtain |W₀|≤2λd₀+nH, and at the
separate peak of W the same bound follows. Consequently
|Z+u|≤2d₀+nH. Use the stock recovery of 261 for the key estimate.

### Closure

The removal comparison at scale 1+n gives
(1+n)H≤0.265(2+0.76)d₀. Thus H≤0.28d₀ and X<d₀ for
positive radius. The contrast costs at most 4d₀ by 257.
The balanced peak argument gives E(V+C₀)≤(21E+0.56δE)d₀<rd₀.
This excludes positive radius. At zero radius use 260's reconstruction.

## Separation and Lean

Take E=m=1, R=35, 0<u≤0.01 and
(a,z,t,p,r,c,y,h)=(0.13,u,u,0.3635−2u,25.05,0.5,9.4435,0.0065).
The rates transferRates have A=75, J=60.273+4u, f=31/(2u)
and n=31/9.8865 between 3 and 4. Neither 260 nor 261 applies.
Both kinetic tests hold with unbounded f/A in this model family.

* [Return filter and coefficient choice](../../../LeanTheory/Design/EnvZDrivenReturnGain.lean)
* [Two readings of donor balance](../../../LeanTheory/Design/EnvZDrivenReturnPair.lean)
* [return_global, return_test, return_family and return_unbounded](../../../LeanTheory/Design/EnvZDrivenReturnGlobal.lean)
