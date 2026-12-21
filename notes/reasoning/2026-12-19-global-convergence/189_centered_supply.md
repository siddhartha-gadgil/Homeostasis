# 189. Global stability above a linear growth bound independent of all transfer kinetics

Lean [EnvZCopyCentered](../../../LeanTheory/Design/EnvZCopyCentered.lean) and
[EnvZCopySupply](../../../LeanTheory/Design/EnvZCopySupply.lean), namespace
`Critical.Copy.Center`. In notation 04 let K=N+O, s be the set point and put

    f = CF/(C+D+F),   G = max(2, 1+ks/K).

For every positive E,R and all positive kinetics, if

    m ≥ E(f/s + kG)

the positive equilibrium attracts all nonnegative starts, uniformly over
compact sets of starts for each parameter choice, and is Lyapunov stable.
See `linear_global` and `uniform_transfer`. The condition is independent of
b,I,J,R. With the other rates normalized to one, 3m≥7E suffices
(`normalized`). The condition scales to zero with E, unlike 158 and 171.
Compared with 70 this gives explicit constants and a complete Lean proof
for a region extending to any E at adequate growth. It leaves a gap with
188 at intermediate m/E. Even a very small E/R need not imply this test.

## Proof

Let y be the positive steady state, θ=y₆/s and d=x−y.
If θ<1 a sufficient, less conservative test (`balanced_global`) is

    kE(1+θ)(K+m+ks) < (1−θ)m(K+m+θks).

For the rows X and scalar D₀ of 188 replace every row Xᵢ by
D₀+(1−θ)(Xᵢ−A₁), subtracting an additional (1−θ)D₀ from the H row.
Write Q,Z,A₁,T,H,V for these new rows. This is injective on class
differences. In addition to dilution and common forcing −kx₀βd₆,
their derivatives are

    J(V−Q)
    B(A₁−Z)+Cτ(T−Z)+Bα(Q−Z)
    A(Z−A₁)+ks(H−θA₁)
    (D+F)(Z−T)
    K(θA₁−H)
    b x₄(T−V)+b y₃(H−V)+I(Q−V).

Also (1−θ)βd₆=βQ−θA₁+(1−β)H. Maximize absolute row values over a
compact core, dividing the absolute H row by t=θ+m(1−θ)/(K+m+ks).
At maximum U the absolute forcing is at most kE(1+θ)U/(1−θ).
Orient the active value positively. Except at H, the listed derivatives
are bounded above by ks(t−θ)U. At H the bound is −K(t−θ)U.
The choice of t equalizes m−ks(t−θ) and mt+K(t−θ). The balanced test
therefore forces strict decrease if U>0, contradicting stationarity
of the squared active value on the complete orbit. This proves `attract`.

At equilibrium phosphate balance and ATP binding give
m y₆ < F y₂ < f E (`supply_bound`). Thus the linear bound implies
m(1−θ)>kEG. Linear interpolation between θ=0 and θ=1 gives
(1+θ)(K+m+ks) ≤ G(K+m+θks) (`gain_bound`), proving the test.
