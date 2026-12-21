# 211. Stability for every sensor abundance via transfer saturation

For all positive rates and totals and m>0 the conclusions of
[210](210_capture.md) hold if

    kB[5R(O+m)+E max(0,O−m)] < m²(N+O+m).

In particular the following conditions suffice for **every** E>0.

1. O≤m and 5kBR≤m².
2. 6kBR≤m² and, writing qₘ=CF/(D+F+m),

       2O≤2m+J,  2O+I≤m+bR,  I≤2qₘ,  O≤qₘ.

See [saturated_global and all_sensor_totals](../../../LeanTheory/Design/EnvZSaturatedGlobal.lean)
and [fast_global](../../../LeanTheory/Design/EnvZSaturatedFast.lean).
Here I denotes dissociation of the transfer complex. The second
case permits arbitrarily fast catalytic removal provided phosphate
delivery and effective ATP capture keep pace. Both tests apply
without a phosphorylation measurement and allow sensor excess.
They do not predict that varying E leaves the output unchanged or
supply a convergence time uniform in E.

## Transfer saturation

Use the coordinates and notation of 210, with H₀=max|H|. The ATP
row bound improves to max|wₜ|≤t₁H₀ for t₁=(qₘ+O)/m. Indeed
(D+F)((q+O)/m−t₁)=qₘ. In the d equation retain the loss −bp*d.
At a maximum of |v| or |d|, orient the larger peak positively.
The v row forces m max|v|≤O H₀ if it is active. In the d row,
if d exceeds (O+qₘR/(R+p*))H₀/m, then r(wₜ−d)≤p*d by r≤R
and the new ATP bound. This is impossible by the same dilution
argument. Thus

    m max|v| ≤ (O + qₘ R/(R+p*)) H₀.

The key compensation is qₘz*=Ft*=Oh*+m(y*+h*+c*+p*).
Consequently ma*qₘR/(R+p*)≤BR(O+m) since ma*≤Bz*.
Use ma*≤BE only for the positive part of O−m. This gives

    m²a*(max|v|−H₀) ≤ B [R(O+m)+E max(0,O−m)] H₀.

See atp_peak, transfer_peak, saturated_cost and return_cost in
[EnvZSaturatedTransfer](../../../LeanTheory/Design/EnvZSaturatedTransfer.lean).
At an oriented H peak combine this with the unchanged ADP stock
bound of 210 to obtain the first theorem (feedback).

## Rapid phosphate delivery

In case 2 use distinct bounds d₁=1/2+t₁R/(R+p*), v₁=d₁+1/2.
Then J(d₁−v₁)+O≤m≤mv₁. For the other row we require

    br(t₁−d₁)−bp*d₁+I/2+O ≤ m d₁.

If t₁≤d₁ this follows from I/2≤qₘ. Otherwise use r≤R to
bound the first two terms by −b(R+p*)/2, then use the binding
inequality. At a positive largest excess of |d| or |v| above
the proposed bounds times H₀ the common excess cancels in the
differences and dilution is strictly inward. Thus max|v|≤v₁H₀.
Since qₘ+O≤2qₘ the same compensation gives

    m²a*(max|v|−H₀) ≤ 2BR(O+m)H₀.

Conclude as before. See free_budget, fast_peak and fast_cost in
[EnvZSaturatedFast](../../../LeanTheory/Design/EnvZSaturatedFast.lean).

## Strict separation

Take m=R=1, E≥10, u≥2 and rates

    (1,1,3u,1,u,3u,u,2u,1/6,1,u).

Then qₘ=3u²/(2+u)≥u. Case 2 gives global stability throughout
while the first saturation inequality and the test of 210 both
fail. See fast_family. This is a mathematical example, without
a claim of experimental calibration.
