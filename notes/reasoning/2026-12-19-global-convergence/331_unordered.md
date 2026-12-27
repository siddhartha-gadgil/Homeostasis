# 331. Productive capture without ordering nucleotide exit rates

For all positive rates, totals and growth m, the equilibrium is globally
asymptotically stable from every nonnegative start, with uniform
attraction on compact sets at fixed parameters, if

    [1+A/B+2D/(D+F)] CF/(D+F) ≤ m.

The six rates following autophosphorylation are unrestricted. The extra
term is twice the probability of ATP release in competition with
phosphorylation, ignoring growth. It can be omitted when A≤D+F by
[330](330_productive.md). The comparison therefore extends to fast
ADP release. It makes no assertion about cellular rates.

For example let m=F=1, C=n, D=4n−1, A=B=5n, n≥2. Capture is
unbounded but the productive rate CF/(D+F) stays at 1/4. The
ordering in 330 fails, αC>1 excludes 329, and 4G+2U(1+A/B)>1
excludes 158. This is an exact family of model parameters.

## Derivation

Keep the diameter s of 330. Use θ for the weight at the ATP end,
d=D+F, U=CF/(d+m), and T for effective turnover as in 329. Set

    P=A+B+2(1−θ)B,    0<θ≤1,    F≤θ[d+C(1−θ)].

It suffices that

    (2(1−θ)B−m)h* < (m+A+B)a*,   P(θC+T) ≤ m(m+A+B).

For A≤d this follows from 330. For A≥d take either common sign on
deviations and write x,h for the signed maxima of X and ξ. Put
L=max(s,h) and W=max(−t). To see W≤2L, assume W>2L. At the maximum
of Z=CX−Bt use

    Z' = CAξ − B(A−d)t − (m+A)Z

to obtain Z≤CL+BW throughout. At the peak of −t,

    (B+C+d+m)W = C(u₂−u₄)+Z ≤ 2CL+BW,

a contradiction. At the X peak, u₄−u₁≤s+2(1−θ)L, so

    (m+A+B)x ≤ Bs+Ah+2(1−θ)BL.

If h≥s and h>0 the ξ equation gives (N+O+m)h≤ky*(x−h), hence
a*h≤h*(x−h) where the stars mark equilibrium values. Together
these inequalities contradict the first condition. Thus h≤s,
strictly when s>0. Consequently |X|<Ps/(m+A+B) for positive diameter.
The drift comparison of 330 gives the result.

It is enough to bound both PU and PθC by Bm. Indeed

    m h* < U z*,   B z* = (A+m)a* + m h*,

so P h* < (A+m)a*+m h*, implying the first condition. The second
follows by BT<(A+m)U from 329. Taking θ=F/d proves the stated
test. More generally θ=F/(d+w) works for 0≤w≤m and w≤C(1−θ)
if PθC≤Bm.

Lean proofs in GlobalEnvZ.Width.Radii are [fast_atp](lean/RadiiFastATP.lean),
[fast_peak](lean/RadiiFastPeak.lean), [weighted_global](lean/RadiiBlendGlobal.lean),
[input_dilution](lean/RadiiBlendSupply.lean), [fast_global, implied_occupancy,
order_free](lean/RadiiFastGlobal.lean), [exit_ratio, productive_unordered,
diluted_unordered](lean/RadiiFastRatio.lean) and [fast_family](lean/RadiiFastFamily.lean).
