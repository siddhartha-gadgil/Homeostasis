# 234. Effective supply near replacement of growth losses

Use positive rates, totals and growth m and equilibrium notation of
[233](233_reserve.md). Put qₘ=CF/(D+F+m), q=CF/(D+F), P=y+h.

**Theorem.** Global asymptotic stability and compact-uniform attraction
from every nonnegative start follow from

    R≥35E,   0.24R≤P≤0.30R,    19 qₘ E ≤ 20 mP.

The only rates explicitly compared to growth belong to the ATP branch.
No individual sensor state needs to be measured. At steady state
Ft=qₘz is phosphate supply, Jc=Oh+mP is forward delivery and
Ft=Jc+m(p+c). Thus qₘE is an upper bound on stationary supply.
The comparison requires that replacing the phosphorylated regulator
lost to dilution uses at least 95% of that bound. This is a stringent
model condition. The published pool observations alone do not verify it.
The inequality depends on the modeled sources and losses.

## Proof

More generally assume 19 E Jc ≤ 20 mP z, implied by the supply test.
Since Jc≥mP this forces 0.95E≤z, so h≤E/20 and 19h≤z.
By 232, qz≤m(P+E)+Oh. Consequently

    19(q+O)hz ≤ 19mPh+19mEh+19Oh(h+z)
              ≤ mPz+19mEh ≤ (9/8)mPz.

Here 8E≤P. In particular wh≤0.075P for w=(q+O)/m.
See [replacement and capacity_global](../../../LeanTheory/Design/EnvZDrivenCapacity.lean).

For this last bound and z≥0.95E use the transfer argument of 233
with σ=E/(20h)≥1. In the donor comparison use σH as upper bound
on H and Ew≤0.675rσ by P≤0.30R and 2R≤3r.
Thus U≤1.75σH, giving z(X−H)≤3.5aσH as 3.5σh≤z.
Return to the actual peak H in the complex equation. It suffices that

    (3.5σR+zw)h < yz.

Indeed 0.175R<0.95(y−0.075P) by P≥0.24R and h≤E/20.
This gives the strict inequality. See
[scaled_stock and scaled_return](../../../LeanTheory/Design/EnvZDrivenReserve.lean)
and [reserve_flux](../../../LeanTheory/Design/EnvZDrivenCapacity.lean).

## Example

[capacity_family](../../../LeanTheory/Design/EnvZDrivenCapacityFamily.lean)
checks all R≥35 at m=E=1 with
(a,z,t,p,c,h)=(0.001,0.96,0.005,0.004,0.005,0.025), P=0.27R,
O=0.32P and α>2R. Both alternatives on the last line of 233 fail
while the supply theorem applies. Conditional occupancy is 25/26.
The construction varies rates along with R and supplies no in vivo calibration.
