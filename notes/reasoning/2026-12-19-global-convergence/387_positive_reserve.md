# Uniform slow transfer at positive normalized equilibrium reserve

[positive_reserve](lean/NetSlowCoreShiftPositive.lean) proves that for
each P≥1 bounding 1/A,1/B,1/C,A/B,B/A,C/D,D/C,F,1/F,O,1/O and
(N+O)/(K a*), a single δ(P)>0 suffices for global asymptotic stability
whenever η=min(J,b(E+R)J/(I+J))<δ. The quantifiers on growth, totals,
starts and compact-uniform attraction are as in [386](386_large_reserve.md).

Thus the rate of binding to ADP-bound EnvZ per free OmpR-P molecule
need only remain a positive fraction of the chemical exit rate of the
removal complex. The fraction may be arbitrarily small if fixed before
choosing δ. It is a condition on equilibrium availability and kinetics.
It does not follow from total sensor abundance alone. Neither the
transfer cutoff nor physiological applicability has been calibrated.

## Bounded reserve

By 386 it remains to consider K a*/(N+O) also bounded above. Enlarge
P to bound both ratios and Y/a*, where Y is the undiluted set point.
Indeed the original window and lower reserve give Y≤P⁵a*. Use [382](382_six_growth.md)
to restrict to small growth. By [383](383_active_pool.md), throughout
a compact invariant core with equilibrium adjoined, Z+y≤D a* with
D depending only on P and Z=a+z+t+h. Write U=Δ(y+h), H=Δh, X=Δa,
j=Δ(Jc). Then |j|≤2ηD a*. At a minimum of U,

    (m+O)(y*+U)=O y + m y* + j.

Hence y*+U≥−a*/6 for η sufficiently small.
[SafeRange](lean/NetSlowCoreShiftRange.lean) bounds both y+l and
y*+l+U between a*/6 and (1+2D)a* for l=a*/3.

## Shifted entropy

Use the entropy of [373](373_storage.md) at p=y*+l, q=y+l, s=p+U,
so H=s−q. Write b₀=K a*/O and

    V=s log(s/q)+q−s+b₀(s−p−p log(s/p)).

The output derivative has an extra binding term −K l X H/q.
[shift_square](lean/NetSlowCoreShiftSquare.lean) proves

    −l X H/q − a* p H²/(qs) ≤ X²/2.

For s≤q, clear denominators and use (Xs+lH)²≥0. For s≥q
write s=q+H. If −X≤2l use (Xq+lH)²≥0 and a*+X≥l.
Otherwise use H≤s, −X≥2l and a*+X≥0. The logarithmic term
H log(s/q) dominates H²/B for B=(1+2D)a*. Therefore
[regular_balance](lean/NetSlowCoreShiftBalance.lean) gives, for
the sensor energy S of 373,

    (S/(ACF)+V/K)' ≤ W j − X²/2 − (B₁/A)Δz²
                         − (B₁D₁/(AC))Δt² − (N+O)H²/(KB),

where B₁,D₁ denote the kinetic rates B,D to distinguish them from
the concentration bounds. W is the normalized linear sensor response
plus [log(s/q)+b₀ U/s−H/q]/K. This works even as y* approaches zero.

## Strict decrease

Write V₂=X²+Δz²+Δt²+H²+U². Subtract εUH with ε=e/(K a*).
The new loss includes eU² with mixed terms in XU and HU.
All coefficients of these mixed terms are bounded by eT for a
common T≥1, and the four original loss coefficients are bounded below
by 1/(2T). The choice e=1/[2T(1+T+T²)] gives loss at least eV₂/2
by [regular_loss_bound](lean/NetSlowCoreShiftLoss.lean). Also
(W−εH)²≤(26T)²V₂ by [regular_work_bound](lean/NetSlowCoreShiftWork.lean).
Add the transfer primitive from [372](372_transfer_mean.md)
with coefficient (26T)²/(e/2). For sufficiently small η the derivative
is strictly negative away from equilibrium, forcing every admissible
core to be a singleton. See [regular_core](lean/NetSlowCoreShiftStrict.lean),
[regular_uniform](lean/NetSlowCoreShiftUniform.lean) and
[middle_reserve](lean/NetSlowCoreShiftMiddle.lean).

For [123](123_uniform_slow.md), a remaining sequence of failures with
η→0 would require K a*/(N+O)→0. The vanishing reserve regime is open
in Lean.
