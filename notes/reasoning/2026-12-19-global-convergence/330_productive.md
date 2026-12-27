# 330. Productive capture and catalytic rates

Use [329](329_turnover.md), with positive growth m, rates and totals.
Assume A≤D+F, so ADP release is no faster than the combined chemical
exits from the ATP-bound state. Either of the following implies
global asymptotic stability from every nonnegative start, with uniform
attraction on compact sets at fixed parameters.

    CF/(D+F) · (1+A/B) ≤ m,      or      α(F+O) ≤ m.

The first test leaves all six downstream rates arbitrary. F/(D+F)
is the probability that phosphorylation wins the competition with ATP
release when dilution is omitted. Fast ATP capture can therefore be
consistent with stability if ATP release is also fast. In the second
test, even the ATP capture rate is unrestricted. In particular F+O≤m
suffices under the same exit ordering. The ordering and rate comparisons
are hypotheses, with no claim about the rates in stimulated cells.

## Common theorem and proof

For 0<b≤1 require F≤b[D+F+C(1−b)]. Then it suffices that
α(bC+T)≤m, with T and all three bounds as in 329. For b=1 the
exit ordering is unnecessary. For the first corollary choose
b=F/(D+F) and use T<(A+m)U/B with U=CF/(D+F+m)≤bC.
For the second choose b=min(1,F/C) and use T<O.

In 329 replace node 1 by w=u₂+b(u₁−u₂). Set t=u₁−u₂, X=Δ(a+h),
ξ=Δh, d=D+F. Let s be the maximum new diameter. For either common
sign write x,h for the signed maxima of X,ξ, using the same sign
on the other variables below. At the X extremum, if t≥0 then
u₄−u₁≤u₄−w≤s, so (m+A+B)x≤Bs+Ah. This works also at b=1.
Otherwise put Z=CX−Bt. Its free EnvZ input cancels exactly.

    Z' = C[(d−A)X+Aξ]−(d+m)Z.

At the X extremum Z≥Cx. Hence at the maximum of Z we get
(d+m)Cx≤C[(d−A)x+Ah], so (m+A)x≤Ah. In either case h≥s
and h>0 imply x<h, impossible by the same ξ equation as in 329.
Thus h≤s, strictly if s>0. Both branches give x≤s and then
(m+A+B)x≤Bs+Ah. This proves |X|<αs for s>0.

Before dilution and common translation the drift at w is

    bC(u₄−w−X)+[F−b(d+C(1−b))]t.

At a top w, t≥0, so this is strictly below bCαs. At a top u₂
we have t≤0 and drift Ft≤0. The same reflection and distinct-pair
argument as in 329 now gives a contradiction. When s=0 both X and
ξ vanish, and b>0 recovers u₁=u₂.

Lean checks [contrast_peak](lean/RadiiContrast.lean), [mixed_peak](lean/RadiiFive.lean),
[blend_gap](lean/RadiiBlend.lean), [mixed_global](lean/RadiiBlendGlobal.lean)
and [productive, productive_input, productive_ratio and catalytic_sum](lean/RadiiProductive.lean)
in GlobalEnvZ.Width.Radii.
