# 230. Separate catalytic removal from reversible dissociation

Use positive rates, totals and growth m. In the positive equilibrium
write P=y+h, X=a+h, K=N+O, β=O/K, α=CF/[B(D+F)] and s=Aα/(kβ).
Here k is the removal association constant, N the dissociation rate
and O the catalytic rate.

**Theorem.** Global asymptotic stability and compact-uniform attraction
for all nonnegative starts follow from

    R≥35E,    8.4E≤P≤0.30R,    16h≤a,
    α≤2  or  O≤15m.

In particular the second alternative imposes no bound on dissociation
or nucleotide competition. The two exits both release sensor, but only
catalysis removes phosphate. A short chemical residence time due to
rapid dissociation is consistent with this result. Slow catalytic
turnover relative to growth and low occupancy are model hypotheses.
Their joint validity in cells is unestablished. The first alternative
covers any catalytic rate. See catalytic in
[EnvZFacetPools](../../../LeanTheory/Design/EnvZFacetPools.lean).

## Piecewise linear proof

Use stars for steady concentrations hereafter. Take the centered rows
of [189](189_centered_supply.md), denoted by Z, θ=y*/s, ρ=ks/K.
Assume for now

    θ≤0.2,   12ky*≤K,   8E≤y*,   α≥2.

Write d for displacement from equilibrium, U=max |Zᵢ| with indices
starting at zero. Use the following norm on class differences.

    B=max(2|d₇|, U+ρ max(θU, |Z₄|)).

In this notation d₇ is physical removal-complex displacement. The
output identity (1−θ)(d₆+(1−β)d₇)=Z₀−θZ₂ gives |d₆|≤2B.
Similarly (1−θ)α(d₀+d₇)=Z₁−Z₂, so |d₀+d₇|≤1.25B.
Neither estimate divides by β. If 2|d₇| is active, use

    d₇' = ky*(d₀+d₇)+ka d₆−(K+m+ky*)d₇.

The incoming terms are bounded by 1.5ky*B, so the derivative of
the active signed linear form is at most −mB.

Otherwise take a maximizing row and its sign. Besides dilution and
common forcing its signed derivative is bounded by
ks max(0,|Z₄|−θU). When |Z₄|≤θU use the signed row multiplied by
1+ρθ. In the other case add ρ times signed row 4. The latter
contributes at most ρK(θU−|Z₄|) besides dilution and forcing,
exactly cancelling the possible positive term since ρK=ks.
Thus at every point a supporting linear form has derivative at most

    (Ca−m)B,      C=2(1+ρ)kβ.

Here C temporarily denotes the cost, distinct from ATP capture.
See [EnvZFacetCost](../../../LeanTheory/Design/EnvZFacetCost.lean) and
[EnvZFacetSupport](../../../LeanTheory/Design/EnvZFacetSupport.lean).

Use the linear sensor balance of [228](228_energy.md), with
E+Φ'≥Ha and 2E≤3H(a*+h*) if 2R≤3r*. A positive maximum of
exp(−CΦ/H) B on a compact core is impossible if CE<mH, by
differentiating the supporting form times this exponential on the
complete path. It suffices that

    3k(O+Aα)(a*+h*) < mK,

as CK=2k(O+Aα). See weighted and averaged in
[EnvZFacetGlobal](../../../LeanTheory/Design/EnvZFacetGlobal.lean).

## Cases

The totals imply 8E≤y* and 2R≤3r*. If K≤3.4m apply 229.
For α≤2 use absolute_sparse in
[EnvZSparseRemoval](../../../LeanTheory/Design/EnvZSparseRemoval.lean)
with S=min(R/35,5P/42), γ=1/2 and complex fraction bound 1/17.
The numerical band proof of 227 works at the smaller comparison total
min(R,25P/6) and extends to R as in 222. Theorem scarce also allows
γ=min(1/2,X/(X+z)) with γαE≤S.

It remains to consider O≤15m, K≥3.4m, α≥2. The complex equation gives
16ky*≤K+m, so 12ky*≤K and kβy*≤m.
If Aα≤5m the phosphate balance D*≤5E, D*≥y*−αE implies α≥3.
Use return_bound of 229 with c=20. Indeed 2c/α≤13.4 and
cE≤2.5y*, with 13.4+2.5<16.

If Aα≥5m then θ≤0.2. Also Aα a*≤m(P+E)+kβy*a*≤1.25my*.
Thus (O+Aα)(a*+h*)≤3.25my* using O≤15m and 16h*≤a*.
Since 3·3.25<12 the piecewise linear proof applies.
See [EnvZFacetCatalysis](../../../LeanTheory/Design/EnvZFacetCatalysis.lean).

## Example

[EnvZFacetFamily](../../../LeanTheory/Design/EnvZFacetFamily.lean)
checks every N>0 at m=E=1, R=35, O=15, k=(N+16)/151.
All other rates and all concentrations are fixed, P=9.45,
16h=a, α>4 and γα>1. Thus the family passes through unbounded
dissociation while missing the competition and total exit tests
of 228 and 229. It varies association along with dissociation.
