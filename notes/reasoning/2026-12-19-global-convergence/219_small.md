# 219. A concentration bound for every positive dilution rate

Keep positive rates and totals, notation of [218](218_exit.md),
s=Aα/(kβ) the closed set point, K=N+O and β=O/K. Assume

    (9/s + 9k/K)(R+E) < 1,      2kR ≤ Aα.

For every m>0 there is global asymptotic stability, with compact-uniform
attraction for all nonnegative starts. In particular fix only Aα and
the three removal rates k,N,O. The radius

    min(1/(9/s + 9k/K), Aα/(2k))

works for R+E below it, simultaneously for every E/R, all positive
transfer rates, all growth rates m>0 and all other rates preserving Aα.
See [small_totals and common_radius](../../../LeanTheory/Design/EnvZLiftedSmall.lean).

The first inequality compares total concentrations with both the closed
set point and the concentration scale K/k of the removal branch. This
gives an explicit dilute regime without ordering growth relative to the
reaction times. R<s/9 excludes the positive closed equilibrium. The
result therefore concerns convergence under growth in a regulator-poor
system. It makes no assertion of perfect adaptation, a uniform relaxation
time or joint experimental support.

## Proof

Use the joint maximum of 218 with w=9/s+9k/K in exp(−wD).
The assumptions imply 9k(R+E)<K and 9R<s. Thus 8ka≤K and
2θ≤β, cθ≤1 with c=1+2ks/K as before. Now

    D' = kβa(s−y)−mD ≥ (8/9)kβas−m(R+E).
    m+wD' ≥ m(1−w(R+E)) + 4(1+c)kaβ > 4(1+c)kaβ.

This proves precisely the loss inequality of joint_attract for each
positive m, even as the strict margin tends to zero.
