# 228. Joint quadratic control and cumulative ADP occupancy

Use [227](227_exit_free.md), including the positive growth assumption.
Write X=a+h, γ=min(1/2,X/(X+z)), P=y+h at equilibrium.

**Theorem.** Global asymptotic stability and uniform attraction on
compact sets of all nonnegative starts follow from

    R≥35E,     0.24R≤P≤0.30R,     γαE≤R/35,     16h≤a.

The last comparison allows one in 17 ADP-loaded sensors to hold OmpR-P.
The previous result required at most one in 65. The test concerns the
distribution within the ADP pool. It imposes no separate time comparison.
Neither the occupancy nor the competition comparison has been established
jointly with the two abundance ranges. As before α≤2 suffices in the
competition condition. See occupancy_global in
[EnvZEnergyGlobal](../../../LeanTheory/Design/EnvZEnergyGlobal.lean).

## A more general result

Put stars on equilibrium concentrations, k for the removal association
constant, K=N+O, β=O/K, s=Aα/(kβ). The theorem averaged requires
positive rates, m,E,R>0, and just

    Aα≥5m,    K≤4m,    2ky*≤m,    2R≤3r*,
    2.7 k Aα (a*+h*) < m².

The proof uses the centered rows of [189](189_centered_supply.md).
It allows large transient ADP occupancy by charging it to changes
in a linear function of the sensor concentrations.

## Joint energy

Let θ=y*/s, ρ=ks/m. Thus ρθ≤1/2 and ρβ≥5. For the centered
rows write U=max |Xᵢ| and V=ρ|X₄|, with row numbers starting at zero.
For any maximizing i take the derivative of the individual smooth
quadratic Qᵢ=Xᵢ²+ρ²X₄². At that point Qᵢ=U²+V².

After removing dilution and the common forcing, the contribution
to Qᵢ'/2 is at most

    mUV + KV(ρθU−V) ≤ m(U²+V²)/2.

Indeed at a largest row the copying terms point inward except for
a possible ks|X₄| input. Retain the damping of the fourth-index row.
The inequality follows at K=0 and K=4m from the squares of U−V and
U−3V respectively and then by interpolation. The forcing contributes
at most

    ka (U+ρV)((β+θ)U+(1−β)V/ρ)/(1−θ)
      ≤ 0.9kaρβ(U²+V²).

Use the output identity in 189, 10θ≤β, ρβ≥5 and 2UV≤U²+V².
Thus Qᵢ'/2≤(0.9kaρβ−m/2)Qᵢ. See
[EnvZEnergyCost](../../../LeanTheory/Design/EnvZEnergyCost.lean) and
[EnvZEnergyPeak](../../../LeanTheory/Design/EnvZEnergyPeak.lean).
If a linear functional L satisfies L'>0.9kaρβ−m/2 on the class,
a positive maximum over rows and a compact core of exp(−2L)Qᵢ
contradicts stationarity along the lifted path. Each active row
gives a smooth test even at ties. The centered rows are injective
on class differences.

## Linear sensor balance

Let b be transfer association. Define

    d=J/(bR+I+J+m),  l=m+dbR,
    q=(1+F/l)/(D+F+m),  u=(1+qC)/B,  H=1+u(A+m),
    Φ=(p+c−dc)/l+qt−u(a+h).

Direct substitution gives

    E+Φ'=Ha+(1+um)h+db(R−r)p/l ≥ Ha.

At equilibrium the last term is at most E/3 since 2R≤3r*.
Hence 2E≤3H(a*+h*). See Weights.balance, bound and capacity in
[EnvZEnergyStock](../../../LeanTheory/Design/EnvZEnergyStock.lean).
Take L=0.9ρβkΦ/H. The weighted theorem requires only
0.9ρβkE<mH/2 alongside the three regime inequalities on Aα,K,ky*.
Since ρβ=Aα/m the last two assumptions of averaged suffice.

## Applying the result

When K≥3.4m use scaled_sparse of 227 with S=R/35 and complex fraction
bound 1/17. Indeed 23/17≤0.4·3.4. Otherwise supply from 227
gives Aα≥5m. Also 2R≤3r* by the totals and ky*≤0.275m by the
complex balance. The phosphate balance gives

    Aα a* ≤ m(P+E)+(K+m)h* ≤ 1.2 m y*.

Here 17h*≤E and P≥8.4E. Thus 2.7 k Aα (a*+h*) is at most
2.7·0.275·1.2·(17/16)m²<m². See flux and occupancy_global.

[EnvZEnergyExample](../../../LeanTheory/Design/EnvZEnergyExample.lean)
checks energy_separation for E=m=1, R=35, P=9.45, a=0.0942,
h=0.0058, K=2. The example has α≤2, kR>0.6m and fails the
one-in-65 cutoff, the split cycle comparison of 209 and the exit
test of 225. It illustrates a mathematical extension of coverage.
