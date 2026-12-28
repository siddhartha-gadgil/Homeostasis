# Explicit convergence test for scarce OmpR

[regulator_uniform](lean/NetSlowCoreAxisGlobal.lean) formalizes the
low-regulator argument of [125](125_uniform_axes.md) when R/E is
small, using extrema in place of invariant mean squares. In the same
window P as [396](396_uniform_slow.md), for every positive dilution,
all nonnegative starts converge to the positive equilibrium with
Lyapunov stability and uniform attraction on compact sets at fixed
parameters if both

    K R/(N+O) < 1/axisWeak(P),       R/E ≤ 1/axisRatio(P).

The transfer rates are arbitrary. This is relevant to regulator
depletion or sensor overexpression. It does not by itself establish
stability at usual cellular abundance ratios. Reducing R at fixed
E and removal rates eventually meets both conditions. Reducing both
totals in the same proportion need not do so. The case of small
normalized sensor dosage in 125 remains open in this formalization.

## Explicit constants

Use the following positive quantities, conservative throughout:

    S = spanCost(P) = P+(1+P)(P+P²),
    A₀ = axisCost(P) = 4+2P+SP,
    axisWeak(P) = A₀+32+16PS,
    M₀ = P+4P²,   T₀=P(P+M₀),
    axisMass(P) = 1+T₀+(1+P)(P+T₀)T₀,
    axisRatio(P) = axisMass(P)(1+16A₀).

For m>M₀ use [381](381_pool_growth.md). Otherwise at equilibrium
F t*=Oh*+m(p*+c*+y*+h*)≤(P+M₀)(R+p*), where p is free EnvZ-P.
Thus t*≤T₀(R+p*), z*≤(P+T₀)t*, a*≤Pz*. The sensor total gives
[E≤axisMass(P)(R+p*)](lean/NetSlowCoreAxisDosage.lean).
Hence p*≥16A₀R. The last inequality can also be used directly
instead of the total dosage test, by axis_test.

## Two ways to estimate the free sensor

Take deviations from equilibrium on a compact invariant core.
Write U=Δ(y+h), H=Δh, X=Δ(a+h), V=Δ(a+h+z)−U and G=ΔZ−U,
where Z=a+h+z+t. Use maximum absolute norms. If both U and H
are bounded by M, [peak comparison](lean/NetSlowCoreAxisPeaks.lean)
gives

    A(‖X‖−M) ≤ B(‖V‖−‖X‖+M),
    C(‖V‖−‖X‖−M) ≤ D(‖G‖−‖V‖)+OM,
    F(‖G‖−‖V‖)+m‖G‖ ≤ OM.

Subtracting U cancels JΔc, even at arbitrarily fast catalysis.
The [delay inequalities](lean/NetSlowCoreAxisScale.lean) now give
‖Δa‖,‖ΔZ‖≤A₀M. Take M=max(‖U‖,‖H‖). Since

    H'+(N+O+m+Ka*)H=Ka*U+KyΔa,

the condition KR A₀<N+O forces [M=‖U‖](lean/NetSlowCoreAxisOutput.lean).
Also ‖Δc‖≤A₀M by the transfer balance, so ‖Δp‖≤2A₀M.

## Tracking and the output maximum

Put X₁=−JΔc, X₂=OH, l₁=I+J+m+bp*, l₂=N+O+m+Ka*,
g₁=Jbp*/l₁ and g₂=OKa*/l₂. Each gᵢ≤lᵢ/4. Write L=(g₁+g₂)M.
The two rows satisfy

    Xᵢ'+lᵢ(Xᵢ−gᵢU)=lᵢ eᵢ,    ‖eᵢ‖≤L/8.

Indeed [the first error](lean/NetSlowCoreAxisRates.lean) has magnitude
g₁ r |Δp|/p*≤g₁M/8. Thus ‖X₁‖≤2L. The unshifted cumulative
peaks give the second sensor estimate ‖Δa‖≤2‖H‖+2SL.
Consequently ‖e₂‖≤(KR/l₂)(2‖X₂‖+2PSL).
Taking W=max(‖X₂‖/2,L) bounds this by W/8, whence
‖X₂‖≤g₂M+W/8 and [W=L](lean/NetSlowCoreAxisRemoval.lean).

Finally U'=−mU−X₁−X₂. At absolute peaks of Xᵢ and Xᵢ−gᵢU,
[respectively](lean/NetSlowCoreAxisFilter.lean),

    ‖Xᵢ‖≤gᵢ M+L/8,     ‖Xᵢ−gᵢU‖≤‖U'‖/4+L/8.

Thus ‖U'‖≤mM+5L/4. At a peak of U, stationarity implies
mM+L≤‖U'‖/2+L/4, [forcing M=0](lean/NetSlowCoreAxisPair.lean).
The [remaining coordinates](lean/NetSlowCoreAxisCore.lean) follow
from the sensor estimates, the ATP row and the totals.
