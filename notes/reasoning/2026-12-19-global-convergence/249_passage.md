# 249. A comparison before return to ADP-bound sensor

Use [247](247_mixed.md) notation, with B the capture rate and
b₀ a proposed relative error bound. G=z+t+p+c, X=a+h, U=p+c.
Unmarked concentrations refer to equilibrium.

**Theorem (passage_global).** For arbitrary positive kinetics and growth,

    R≥35E,   0.24R≤P≤0.30R,   E≤1.01a

suffice for global asymptotic stability from all nonnegative states
with compact-uniform attraction. Compared with [248](248_tight.md)
the allowed (E−a)/a increases twentyfold, without any restriction on
competition or donor partition. The ADP-bound fraction a/E is still
at least 100/101, an extreme, experimentally unverified hypothesis.
This state excludes the removal complex.

## A rate-independent bound for the open part of the cycle

**Lemma (Passage.one_side and Passage.absolute).** On a compact core,
for any real s and d₀,e₀≥0, if at all points

    s Δa ≤ d₀a,     s p(x)Δr ≥ −e₀r,

then s ΔG≤d₀G+e₀ everywhere. Consequently the peak X₀ of |ΔX|
is at most d₀G+e₀ if X₀+H₀≤d₀a and p(x)|Δr|≤e₀r, where
H₀ is the peak of |Δh|. No abundance or occupancy hypothesis enters.

For a vector u in coordinates z,t,p,c use the four linear rows

    B Z = u_z+u_t+u_p+u_c,   (D+F) T = u_t+C Z,
    J L = u_p+u_c+F T,       br N = u_p+F T+I L.

The rows solve the balance equations of the open linear sensor chain
with r held at equilibrium and ADP binding as the exit. Apply them to
u=sΔ(z,t,p,c)−d₀(z,t,p,c)−e₀(0,0,1,0).
Writing f for its derivative, the four inequalities are

    f_z+(B+C+m)u_z≤D u_t+J u_c,     f_t+(D+F+m)u_t=C u_z,
    f_p+f_c+m(u_p+u_c)≤F u_t−J u_c, f_p+(br+m)u_p≤F u_t+I u_c.

The transfer error cancels in the third equation. The shift on p
absorbs it in the fourth. Substitution gives Z'+mZ≤−u_z and
the corresponding inequalities for T,L,N with indices t,c,p.
At their separate signed maxima, denoted here by the same letters,

    (B+C+m)Z≤DT+JL,   (D+F+m)T≤CZ,
    (I+J+m)L≤brN,     (br+m)N≤FT+IL.

If Z>0 the first two inequalities force L>0, the third gives N>0,
and adding the last two yields T>0. Summing all four is then
impossible. Hence Z≤0, which is the desired result. This measures
the whole pool without accumulating a loss for each repeated cycle.

## Closing the feedback

Use the preliminary cases of 248, leaving n≥1.99, O≥nm. By 247,
G(x)≤2.2G and G(x)≤1.5G when n≥40.
Use the radii of 247,

    X₀≤0.8Gb₀,   V≤Pb₀,   C₀≤5Gb₀,   H₀≤0.02ab₀.

If the least b₀ is positive, |Δr|≤0.44rb₀ as before. Since
2.2·0.44<1, parallel feedback still gives Y≤3Gb₀, T,C₀≤4Gb₀
and the removal bound improves strictly. Here T again denotes
the peak ATP deviation.

For n≥40 the signed residual argument of 247 gives V<Pb₀.
For n≤40 we obtain V<0.5Pb₀ instead. Otherwise at the peak of
the absolute high balance deviation of 248, the cost of both
corrections is at most 2[(7+0.8n)G+0.02a]b₀. Hence |ΔP|≥0.35Pb₀.
With s its sign, sΔy≥0, sΔa≤0.028ab₀ and
sΔ(U+P)>0.028(U+P)b₀ contradict the stationary high balance
as in 248. Thus in this range |Δr|≤0.23rb₀.

In both ranges p(x)|Δr|≤0.71Gb₀r since 1.5·0.44 and 2.2·0.23
are smaller than 0.71. Also X₀+H₀≤0.028ab₀. The new comparison
gives X₀≤0.738Gb₀. All four bounds improve strictly.

## Separation

Take E=m=1, R=35, n>0, 0<u≤0.0004, and

    (0.991−2u,u,u,0.003,25.547,0.003,9.447,0.003).

The rates passageRates give P=0.27R, Oh=n+1, loadRatio=n,
and U/S unbounded for every fixed n. The old single concentration
test and 20U≤S both fail. The example varies the kinetics and
makes no claim of physiological calibration.

## Lean

* [Passage.dissipation, shifted, compare, one_side, absolute](../../../LeanTheory/Design/EnvZDrivenPassage.lean)
* [Errors.wide_donor, Errors.passage, Mix.moderate_error](../../../LeanTheory/Design/EnvZDrivenPassageBox.lean)
* [passage_global](../../../LeanTheory/Design/EnvZDrivenPassageGlobal.lean)
* [passage_family and passage_unbounded](../../../LeanTheory/Design/EnvZDrivenPassageFamily.lean)
