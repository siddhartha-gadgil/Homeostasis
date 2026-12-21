# 217. Global stability from a single association rate

Use the notation of [216](216_transit.md). For all positive rates,
growth and prescribed totals, the single inequality

    64 k R ≤ m

suffices for global asymptotic stability with compact-uniform attraction
of all nonnegative initial data, even off the prescribed totals.
See [single_rate_global](../../../LeanTheory/Design/EnvZLiftedAbundance.lean).
This compares an upper bound on removal complex formation per free
ADP-bound sensor with dilution. Neither sensor abundance nor any other
rate needs bounding. The factor 64 is sufficient, with no claim of
sharpness or experimental validation. In particular this gives no
small-growth guarantee at fixed positive k and R.

When 2Aα≤m use binding_global. Otherwise split at E=R.

## E≤R

Use the centered rows of EnvZCopyCentered with β=O/(N+O),
s*=Aα/(kβ), θ=y*/s* and H row scale t=m/(4ks*).
Weight all rows by exp(−16kD/m), using the absolute state in
D of EnvZCopyLift. The phosphate balance gives

    D' = a(Aα−kβy)−mD,    D≤E+R.
    m_eff = m + 16kD'/m ≥ m/2 + 12kaAα/m.

Indeed 32k(E+R)≤m and 4kβy≤Aα. At a weighted peak the product
rule gives just this effective loss. Now θ≤t, 16θ≤1 and 2t≤β.
At the maximizing state the common forcing is bounded by
2kβa(1+θ)/(1−θ) times the local unweighted radius. This coefficient
is strictly below (m_eff−m/4)t, while ks*t=m/4. The centered
comparison excludes a positive peak. See
[tilted_global](../../../LeanTheory/Design/EnvZLiftedTilt.lean).

## E≥R

If 6mτ≥1 apply transit_global with c=12. Otherwise at least one
of a*, p* is ≥R/6. Indeed if both are smaller, the steady removal
flux plus dilution of h is at most mR/6. Hence Jc*≤2mR and
Ft*≤4mR/3. Since F≥6m we get qz*≤Ft*+mt*≤2mR. Thus
z*+t*+c*≤2mRτ≤R/3 and h*≤R/6, contradicting E≥R.

In addition to a*(M₃−L)≤2RL from 216 we have p*(M₃−L)≤2RL.
For M₃>L use the fourth-index peak where M₄≥M₃ and the binding
drive is at most bR max(0,M₂−M₄)≤2bRL. Consequently M₃≤13L
and M₂≤15L. Nucleotide cancellation gives |X|≤58L. The strict
return inequality for L>0 would give mL<60kRL. See abundant,
phosphorylated_pool and abundant_stock in the theorem file.
