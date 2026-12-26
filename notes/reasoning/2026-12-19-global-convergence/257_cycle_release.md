# Effective ATP throughput in the ADP comparison

Keep the conditions of [256](256_catalytic.md) except that now

    A ≥ min(F, 1.25 CF/(C+D+F+m))

suffices. The rate f=CF/(C+D+F+m) is steady ATP throughput per
unit of free plus ATP-bound sensor, since f(z+t)=Ft. Thus productive
exit may be much faster than ADP release when ATP occupancy within
this pool is small. The kinetic alternative for the complex remains
0.30kR≤0.04Q. The hypotheses still require independent justification.
See `cycle_release` and `cycle_release_test` in
`EnvZDrivenCatalyticGlobal.lean`.

## Proof

Write S=z+t. For the additional case 1.25f≤A we have
nBz=Ft≤0.8AS. As before, in the nontrivial case α≥2,
2Bz≤(F+m)t≤(A+m)S. When C≤4d, t≤0.8S and hence
2.5Bz≤1.25(F+m)t≤(A+m)S. The proof of 256 for X,H,nH,T
uses only these comparisons, giving X<d₀, H≤0.19d₀, nH≤0.68d₀,
T≤3.4d₀ and n(X−H)≤3d₀.

For A≤D+F the weighted contrast Z=nΔ(a+h)−γΔt satisfies

    Z' = −dZ + n(D+F−A)Δ(a+h) + nAΔh.

Thus |Z|≤n max(X,H)≤3d₀+nH. This supplies the required
correction estimate even when F/(A+m) is arbitrarily large.
The remaining steps of 256 apply unchanged. See
`BalanceRow.stock_contrast`, `BalanceRow.cycle_scale` and
`BalanceRow.branch_control` in `EnvZDrivenCatalytic.lean`.

## Separation

In `EnvZDrivenCycleRelease.lean`, `cycle_exit_family` and
`cycle_exit_unbounded` use E=m=1, R=35, P=9.45, A=100,
t=u, z=0.6−u, a=0.05, h=0.0015, U=0.3485 and Ft=31.
The effective rate is 31/0.6 while F/A=0.31/u for 0<u≤0.1.
Capture rates vary with u, so this is a comparison of model
parameters at fixed throughput.
