# 209. Separating the removal complex from the ADP pool

Assume the positive kinetics, m≥0, E>0, positive equilibrium at
prescribed totals, R≥35E and 1/5≤f=(y+h)/R≤3/10 of [208](208_flux.md).
Suppress stars on equilibrium concentrations. Define

    X=a+h,  D₀=X+z,
    γ=min(1/2,X/D₀),  θ=min(1/2,h/D₀),
    K=N+O, Q=K+m, q=CF/(D+F), α=q/B, ν=1/(1/q+1/F+1/J).

Global asymptotic stability and uniform attraction on compact sets
of admissible starts follow if

    γ α ≤ 1,        θ ν ≤ K+θ N.

In particular it suffices to have

    α≤2 or σ(fR) α≤1,      ν k fR ≤ K(Q+k fR)+N k fR,

where σ(Y)=B/(B+m+AQ/(Q+kY)) and the second comparison is always
required. Indeed σ(y)=X/D₀≤σ(fR) and θ≤h/X=ky/(Q+ky)≤k fR/(Q+k fR).
See split_global and weak_capture in
[EnvZComplexGlobal](../../../LeanTheory/Design/EnvZComplexGlobal.lean).
Weak binding here refers to a quantitative model comparison. No
sensor distribution measurement is needed for the second test.

## Proof

If h/D₀≥1/2 then γ=θ=1/2 and [204](204_allocation.md) applies.
Otherwise use θ=h/D₀. Use the potential l of 208, which exists
because αX≤2E≤y. Put e=max(0,(λ−N)/K), w=1+l.p−λ/J. By 208,

    λ/ν+w+l.a/α=1,  θe≤λ/ν,  b=2(γ l.a+θe)≤2−2w.

We need L≤bE on compact cores and a norm width (1+b)E.
Only h carries e. In [EnvZWeightedNorm](../../../LeanTheory/Design/EnvZWeightedNorm.lean)
the allowance for a when centering L on [−1,0] is now l.a,
while h has allowance l.a+e. This gives width E+2 l.a X+2 e h.
Centering instead on [−1,l.a] requires only the allowance e at h,
giving E+l.a E+2 e h. As before M=L+c+h uses the same allowances
and intervals extended by one on the right. Choose the first width
if γ=X/D₀, the second if γ=1/2. Since D₀≤E both fit the required
bound with the indicated choice. Also h≤E/2.

On a compact core set Y=max(2y,max free OmpR-P). At a maximum of
the removal complex its concentration is at most kY/(Q+kY) times
the ADP stock there. By [197](197_stock.md) it is therefore at most

    BkY E/((B+m)(Q+kY)+AQ) ≤ (Y/y)θ E.

Indeed the denominator increases, and the expression on the left
at Y=y equals θ E by the stationary balances. The ADP stock bound
is (Y/y)γ E by [207](207_peak.md) or simply the total when γ=1/2.
Thus L≤(Y/y)(b/2)E≤(Y/y)E. Apply pool_core_width as in 207.
If Y>2y then Y≤y+2E+(Y/y)E, impossible since y≥6E. Hence L≤bE.
Use centered_global as in 208. See removal_peak, split_upper and
split_peak in [EnvZComplexPeak](../../../LeanTheory/Design/EnvZComplexPeak.lean)
and split_time in EnvZComplexGlobal.

## Two independently small speeds

For m=E=1, R=35 and rates

    (120,B,116,1,376/15,160/11,1,14,u/100,u,u),   0<B≤6,  0<u≤1,

the theorem holds throughout without assuming any phosphorylation
measurement. The total and ATP and transfer balances give
14c=y+h+uh, (376/15)t=15c+p, z=7t/30, (160/11)pr=16c.
Hence y+h≤8.1. If y+h<7 then r≥27, h≤a by binding balance,
and 121a+h≤6z. These inequalities and the balances contradict
the unit sensor total. Thus 7≤y+h≤8.1, and substitution proves
the weak_capture comparisons. Here Bα≥100 and ν≥8.
When 100u≤B, the common weight comparison γν≤K+γN of 208 fails
since γ≥B/127 by ADP balance.
See slow_range, slow_family and slow_separate in
[EnvZComplexFamily](../../../LeanTheory/Design/EnvZComplexFamily.lean).

The removal association, dissociation and catalytic rates scale
together. The chemical ratio N/k and branching fraction O/K stay
fixed while growth continues. The theorem permits both unbounded
competition odds and unbounded ν/K. It excludes the zero endpoints
and gives no uniform relaxation time over the parameter family.
This is a model example without experimental calibration.
