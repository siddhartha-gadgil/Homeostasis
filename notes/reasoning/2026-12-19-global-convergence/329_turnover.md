# 329. A stability test from ATP capture and the ADP exchange ratio

Use the physical notation of 326–328. For arbitrary positive kinetics,
protein totals and growth m, global asymptotic stability from every
nonnegative start, with uniform attraction on compact sets at fixed
parameters, follows from

    C(1+A/B) ≤ m.

This uses only ATP capture and the ratio of ADP release to ADP binding.
The other eight rates can vary independently. For example when B≥A,
2C≤m suffices even with arbitrarily fast removal. No rate comparison
here is an empirical estimate. The result addresses a regime where
growth competes with nucleotide capture.

## Stronger tests

Write U=CF/(D+F+m), G=CF/(C+D+F+m), H=GJ/(G+J+m) as in 326.
With y* the free phosphorylated output set

    α=(A+B)/(m+A+B),  q=O/(N+O+ky*),  T=qky*.

The main criterion is α(C+T)≤m. In particular α(C+O)≤m suffices,
which improves 328. An upper bound for T is

    min(O, kHE/m, (A+m)U/B).

The first two entries follow from q≤1, T<O and my*<HE by 326.
For the third, the removal balance gives

    T(a*+h*)=(O+qm)h* ≤ (O+m)h* < Uz*.

Here Uz* equals the phosphorylation flux and exceeds removal plus
dilution of h* by the other phosphate dilution terms. Use
Bz*≤(A+m)(a*+h*) to conclude. Finally U≤C, so
α(C+(A+m)U/B)≤C(A+B)/B. This argument estimates effective
turnover even when neither the catalytic speed nor the free output
is known. The expression T is a kinetic coefficient. It differs from
the catalytic flux per unit of ADP stock by qm h*/(a*+h*).

## Proof by a change of coordinate

In the diameter argument of 328 take nodes 1,2,3,4,6 and add
v=u₆+qξ, where ξ=Δh=u₅−u₆. The same two signed maxima give
|ξ|<s and then |X|<αs if the diameter s is positive. Before common
translation and dilution the added drift is

    Oξ+q[ka(u₄−u₅)+ky* X−(N+O+ky*)ξ]
      = qka(u₄−u₅)+TX.

At a top v we have ξ≥0 and u₄≤v≤u₅. Thus this drift is strictly
below Tαs. At a top u₆ we have ξ≤0 and nonpositive drift. Only
node 1 can also contribute a positive term, strictly below Cαs.
Reflection gives the bottom bounds. A maximizing pair consists of
distinct nodes, so its drift difference is strictly less than
(C+T)αs≤ms. This is impossible as in 328.

Lean in GlobalEnvZ.Width.Radii proves [blend_gap](lean/RadiiBlend.lean),
[blend_global](lean/RadiiBlendGlobal.lean), [turnover_global,
turnover_balance, turnover_input, capture_input and capture_ratio](lean/RadiiBlendSupply.lean),
and [turnover_bounds, supply_sum and exchange_sum](lean/RadiiBlendBounds.lean).
