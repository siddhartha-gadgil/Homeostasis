# 213. A product bound uniform over all sensor abundances

In the notation of [212](212_lift.md), let m,R>0 with all rates
positive. Either condition suffices for global asymptotic stability
and compact-uniform attraction for every E>0.

* 2A²≤m² and 6BkR≤m².
* A≤O+m and (2mA+6B(O+m))kR≤m²(O+m).

Here A is ADP release, B is ADP binding, k is association of
OmpR-P with ADP-bound EnvZ and O is catalytic phosphate removal.
The first test leaves the removal chemistry unrestricted apart
from the binding product. In particular it removes the independent
ceiling kR<m/2 in the simpler test of 212. The second allows a
large ADP release rate when removal is sufficiently fast. Both
are sufficient tests, with no experimental assertion that ADP
release is slow relative to growth or that the rates are matched
in this way. See [slow_release_global and fast_removal_global](../../../LeanTheory/Design/EnvZLiftedCutoff.lean).

More generally assume A≤O+m and choose d≥0 satisfying

    m(2A²−m²) ≤ d(A+m)(O+m).

It suffices that (d+6B)kR(O+m)<m²(N+O+m). The two cases above
take d=0 and d=2mA/(O+m), respectively.

## Stock estimate

Use the lifted trajectory and shifted rows with β=A/O from 212.
Write l=AL/(O+m)≤L and take c=max(L,2ql/m). We have
|βe|≤l. At a maximum of |u| the first equation gives the
improvement (A+m)max|u|≤A(c+αl). Put X₀=max|X|. We claim

    (A+m)mX₀ ≤ m(2A+m)l + 4B(A+m)L.

For c=2ql/m use αX=w̄_z−u+αβe and |w̄_z|≤c. For c=L put
P=Δ(p+c_complex) and T=Δt. Then |P|≤2L because P=w̄ₜ−v̄.
The ATP equation and conservation give max|T|≤X₀+max|P|.
Take the peak of Y=X−βe, which satisfies

    sY=−(A+B)(Y+βe)−B(T+P).

Using X₀≤max|Y|+l gives (A+m)X₀≤(2A+m+2B)l+4BL.
Multiply by m and use ml≤AL to obtain the claim.
See [release_rows, release_direct and release_stock](../../../LeanTheory/Design/EnvZLiftedRelease.lean).

## Closing the estimate

At an oriented peak G=L retain H≥mL/(O+m) in the binding
term ky(X−H). The stock estimate implies

    m(X−H) ≤ [4B+m(2A²−m²)/((A+m)(O+m))] L ≤ (4B+d)L.

Now y≤R applies because the upper bound is nonnegative.
Use the unchanged transfer estimate of 212 for the remaining
2B contribution and retain the dissociation term as there.
The strict inequality forces L=0. See release_peak,
release_excess and release_global in the cutoff file above.
