# N-010 Multisite phosphorylation: monostability vs multistationarity

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-010` |
| Title | Distributive `n`-site phosphorylation: certified multistationarity witnesses, certified monostable regions, global stability there |
| Kind | case study + research approach |
| Addresses | `Q-2`, `G-4`, `G-3` |
| Depends on | `N-002`, `N-003` (compiled); `N-011` (certificates); `N-012`, `N-017` (global stability part) |
| Dependency requirement | compiled mass-action field and compatibility classes; compiled certificate checkers with soundness |
| Produces | (1) exact 2-site model from the sources; (2) a certified multistationarity witness: explicit rational `k`, totals and ≥2 (≥3) positive steady states in one class, each enclosed by a rational box with a certified unique zero (interval Newton / Krawczyk via `Certificates/Contraction.lean`, `RadiiPolynomial.lean`); (3) a certified monostable region; (4) for `n ≥ 3`, a research brief on the boundary |
| Difficulty | (2) moderate; (3) hard; (4) research |
| Status | active: 2-site multistationarity, persistence, bistability and a **certified monostable region verified** (2026-11-28) |
| Implementation status | (1), (2) done for `n = 2` (exact rational witness); (3) done on the slice `E_tot = F_tot` at the witness rates; (4) open |
| Implementation evidence | `Design/FutileCycle.lean`, `Design/TwoSitePhosphorylation.lean`, `Design/TwoSiteBistability.lean`, `Design/TwoSiteMonostable.lean`, `Design/TwoSiteOuterStability.lean`, `Design/TwoSiteUnequal.lean`, `Design/TwoSiteRatio.lean`, `Design/TwoSiteCount.lean`, `Design/TwoSiteStability.lean`, `Design/TwoSiteInstability.lean`, `Design/TwoSiteMiddle.lean`, `Design/TwoSiteBelow.lean` |
| Lean evidence | `fut_persistent`; `two_multistationary`, `two_persistent`, `two_deficiency`; `two_bistable`, `twoX_classStable`, `twoX'_classStable`, `twoRM_not_isHurwitz`, `two_class_steady`, `two_class_trichotomy`; `two_slice_existsUnique`, `two_slice_classStable`, `two_slice_three`, `two_slice_sym_unstable`, `two_slice_outer_classStable`, `two_slice_bistable`; `two_totals_existsUnique`; `two_monostable_iff`, `two_totals_multistationary`; `two_totals_atMostThree`, `two_totals_exactly_three`; `twoRS_isHurwitz`, `two_totals_classStable_of_K`, `two_totals_classStable`; `twoRS_isHurwitz_iff`, `two_totals_isHurwitz_iff`; `two_totals_middle_unstable`, `two_totals_middle_unstable'`; `two_totals_monostable_small` |
| Audit evidence | not audited |
| Last updated | 2026-11-28 — bistability compiled |

## Purpose and scope

Q-2. Multistationarity of the 2-site system is established in the literature (`S-WS08`,
`S-CFMW17`); exact counts and regions must be read from the sources (`C-WS`, `C-CFMW` unverified).

A multistationarity **witness** is the cheapest certificate: existence of several zeros in one
class reduces to validated root enclosures — the template already contains contraction / radii
polynomial checkers. A monostability certificate over a parameter region is much harder (correction
`X-7`): it needs either an injectivity sign certificate on the region or a Positivstellensatz
emptiness certificate parametrized by the region.

## Claims and evidence

| Claim | Status |
| --- | --- |
| One-site futile cycle persistent for all positive rates | **compiled** `Design.fut_persistent` |
| 2-site distributive phosphorylation is multistationary (two distinct positive steady states in one class, exact rational witness) | **compiled** `Design.two_multistationary` |
| 2-site system persistent for all positive rates | **compiled** `Design.two_persistent` (siphon certificate) |
| 2-site system has deficiency 2 | **compiled** `Design.two_deficiency` |
| Bistability at the witness rates: the class `E = F = 3`, `S = 8` has three positive steady states; the two rational ones are locally exponentially stable in the class, the symmetric middle one has a positive real eigenvalue | **compiled** `Design.two_bistable`, `twoX_classStable`, `twoX'_classStable` |
| Every symmetric steady state `(s,s,s,e,e,2se,se,2se,se)` with `s > 1` is linearly unstable at the witness rates | **compiled** `Design.twoRM_not_isHurwitz` |
| ... and with `s < 1` is Hurwitz (all Hurwitz determinants have positive coefficients) | **compiled** `Design.twoRM_isHurwitz` |
| Monostable region: at the witness rates, every class with `E_tot = F_tot = c`, `S_tot = σ ≤ 3 + 3c/2` has exactly one positive steady state, locally exponentially stable in its class when `σ < 3 + 3c/2` | **compiled** `Design.two_slice_existsUnique`, `Design.two_slice_classStable` |
| For `σ > 3 + 3c/2` exactly three positive steady states, the symmetric one unstable (pitchfork at `σ = 3 + 3c/2`) | **compiled** `Design.two_slice_three`, `Design.two_slice_sym_unstable` |
| For `σ > 3 + 3c/2` the two asymmetric states are locally exponentially stable in their class: bistability throughout the region | **compiled** `Design.two_slice_outer_classStable`, `Design.two_slice_bistable` |
| Unequal enzyme totals: if `F_tot ≥ 2E_tot` or `E_tot ≥ 2F_tot`, exactly one positive steady state for every `S_tot > 0` (witness rates) | **compiled** `Design.two_totals_existsUnique` |
| For `E_tot < F_tot < 2E_tot`, at least three steady states for all large `S_tot`; the multistationary set is an up-set in `S_tot` | **compiled** `Design.two_totals_multistationary`, `Design.two_totals_three_of_neg`, `Design.twoQ_neg_mono` |
| **The ratio 2 is sharp**: monostable for every `S_tot > 0` iff `F_tot ≥ 2E_tot` or `E_tot ≥ 2F_tot` | **compiled** `Design.two_monostable_iff` |
| **At most three** positive steady states in every class, for all totals (witness rates); exactly three for ratios in `(1/2, 2)` and large `S_tot` | **compiled** `Design.two_totals_atMostThree`, `Design.two_totals_exactly_three` |
| **Stability criterion for every steady state**: with `(S₀, r, F)` coordinates, `Δ₂…Δ₅` have positive coefficients and `a₆ = 144F²K`; `K > 0` ⇒ locally exponentially stable in the class | **compiled** `Design.twoRS_isHurwitz`, `Design.two_totals_classStable_of_K` |
| Unique state stable when one enzyme total is at least twice the other | **compiled** `Design.two_totals_classStable` |
| **Hurwitz iff `K > 0`** at every positive steady state (any totals); `K < 0` gives a positive real eigenvalue, `K = 0` a zero eigenvalue | **compiled** `Design.twoRS_isHurwitz_iff`, `Design.two_totals_isHurwitz_iff`, `Design.twoRS_not_isHurwitz` |
| **In every class with three steady states, ordered by `r = E/F`, the outer two are stable and the middle one unstable** (unequal totals; equal totals by `two_slice_bistable`) | **compiled** `Design.two_totals_middle_unstable`, `Design.two_totals_middle_unstable'` |
| **Small substrate ⇒ monostable, for all enzyme totals**: `S_tot ≤ 3 + (3/2)·min(E_tot, F_tot)` gives exactly one positive steady state (sharp at `E_tot = F_tot`) | **compiled** `Design.two_totals_monostable_small` |
| Threshold `S_tot*`: 6.46 (ratio 1.05), 8.24 (1.1), 16.0 (1.25), 52.5 (1.5), 289 (1.75), 2149 (1.9), with `E_tot = 1` | numerical observation (minimizing `−A/B` on `(ρ₁, ∞)`) |
| Monostability for all totals under the rate condition `K₁a₂b₁ ≥ K₂a₁b₂`, `K₁(a₂ + b₁) ≥ K₂(a₁ + b₂)` | observation (Jacobian determinant of the totals map has nonnegative coefficients); not formalized — the sign-vector injectivity test fails |
| The class contains exactly three positive steady states, two stable and one unstable | **compiled** `Design.two_class_steady`, `Design.two_class_trichotomy` |
| The middle state is nonlinearly unstable | not formalized (only linear instability) |

## Difficulty, barriers and readiness

Source reading ready now; the witness (2) becomes lean-ready with N-002.

## Outputs and next dependencies

Answers part of Q-2; exercises the G-3 pipeline end to end.

## Progress (2026-11-28)

The one-site futile cycle `S + E ⇌ ES → E + P`, `P + F ⇌ FP → F + S` is formalized
(`Design/FutileCycle.lean`) and proved **persistent for all positive rates** via a siphon
certificate (`fut_persistent`). Next: the 2-site system (multistationarity witness) and its
siphon certificate.

## Two-site witness (2026-11-28, `LeanTheory/Design/TwoSitePhosphorylation.lean`)

Exact witness instead of interval enclosures: at a steady state each step balances its flux, so
`S₀E = a₁S₀E`, `S₁E = a₂S₁E`, `S₂F = b₂S₂F`, `S₁F = b₁S₁F` and `S₁ = K₁(E/F)S₀`, `S₂ = K₂(E/F)S₁`
— steady states are rational in `(S₀, E, F)`. For two chosen points, equal totals are **linear**
in `(a₁, a₂, b₁, b₂)`; an LP finds a positive solution and an exact rational one is read off
(`K₁ = K₂ = 1`, `a = (2, 1)`, `b = (1, 2)`), realized by `κ = (4,1,1,3,1,2,4,1,1,3,1,2)`. The two
steady states `(½, 1, 2, 1, ½, 1, 1, 2, ½)` and `(2, 1, ½, ½, 1, 2, ½, 1, 1)` have totals
`E = F = 3`, `S = 8`; their difference is `(3/2)ζ₀ + (5/2)ζ₂ + 3ζ₃ + (5/2)ζ₅ + ζ₆ − (1/2)ζ₉`.

Persistent and multistationary: the siphon criterion keeps trajectories off the boundary but does
not give uniqueness. Open: a third steady state and the stability pattern (bistability), a
certified monostable region (Q-2), `n ≥ 3`.

## Bistability (2026-11-28, `LeanTheory/Design/TwoSiteBistability.lean`)

Coordinates on the stoichiometric subspace keep `(S₁, S₂, S₀E, S₁E, S₂F, S₁F)`; the stoichiometric
subspace is exactly the kernel of the three totals (`two_mem_of_cons`). At the witness rates the
restricted Jacobian is `twoR x`, linear in `x`.

- **Stable states.** `twoR twoX` and `twoR twoX'` are exact rational matrices with the same
  characteristic polynomial `λ⁶ + 73/2 λ⁵ + 474 λ⁴ + 2734 λ³ + 7274 λ² + 7530 λ + 324`; its Hurwitz
  determinants are positive (format 8, degree 6), so both states are locally exponentially stable
  within the class.
- **Middle state.** The symmetric family `x = (s, s, s, e, e, 2se, se, 2se, se)` is a steady state
  for all `s, e > 0`; the class condition gives `e(1 + 3s) = 3`, `9s² − 3s − 8 = 0`, so
  `s* = (3 + √297)/18 ≈ 1.124`. The characteristic polynomial of the restricted Jacobian has
  constant term `−432 e²(s − 1)(2e + 3s + 1)` (negative iff `s > 1`) and positive value at `λ = 1`;
  by the intermediate value theorem there is an eigenvalue in `(0, 1)`. Hence every symmetric
  steady state with `s > 1` is linearly unstable, in particular the middle state.

**Exact count** (`two_class_steady`, `two_class_trichotomy`). No resultant or Sturm certificate is
needed: at a steady state `S₀E = 2S₀E`, `S₁E = S₁E`, `S₂F = 2S₂F`, `S₁F = S₁F` (as monomials), and
the flux balances give `S₀E = S₁F` and `S₁E = S₂F`. Multiplying the difference of the two enzyme
totals by `F` factors it as `(E − F)(F − S₀E) = 0`:

- `E = F` forces `S₀ = S₁ = S₂`, then `e(1 + 3s) = 3`, `9s² − 3s − 8 = 0`: one positive root;
- `F = S₀E` forces `S₁ = 1`, `S₀S₂ = 1` and `S₀ + S₂ = 5/2`: `S₀ ∈ {½, 2}`, the two rational states.

So the class has exactly three positive steady states: two locally exponentially stable, one
linearly unstable. Open: nonlinear instability of the middle state; global behaviour (basins);
a certified monostable region; `n ≥ 3`.

## Certified monostable region (2026-11-28, `LeanTheory/Design/TwoSiteMonostable.lean`)

**General rates (oracle, not formalized).** Parametrize steady states by `(S₀, E, F)` with
`S₁ = K₁S₀E/F`, `S₂ = K₂S₁E/F` (`a₁, a₂, b₁, b₂` the binding constants, `K₁, K₂` the effective
site equilibrium constants). In log coordinates the Jacobian determinant of the totals map has 15
monomials; the only possibly-negative coefficients are multiples of `K₂a₁b₂ − K₁a₂b₁` and
`K₂(a₁ + b₂) − K₁(a₂ + b₁)`. So under `K₁a₂b₁ ≥ K₂a₁b₂` and `K₁(a₂ + b₁) ≥ K₂(a₁ + b₂)` every steady
state is nondegenerate (no fold bifurcations) — the known catalytic-constant condition
(Conradi–Mincheva type; not checked against the source). Turning this into uniqueness needs degree
theory, which Lean/Mathlib lacks; the Cauchy–Binet sign-vector injectivity test (expand
`T(p′) − T(p) = V diag(μ) A δ` over the 7 monomials) **fails**: two terms, `−K₁K₂b₂` and `−K₁K₂a₁`,
are negative for all rates. Barrier recorded.

**Exact slice (compiled).** At the witness rates `twoK` and totals `E_tot = F_tot = c`,
`S_tot = σ` (`TwoSlice c σ`, a union of compatibility classes by `TwoSlice.of_sub_mem`), the
factorization `(E − F)(F − S₀E) = 0` classifies everything:

| Region | Positive steady states | Stability |
| --- | --- | --- |
| `σ < 3 + 3c/2` | exactly one (symmetric, `s < 1`) | locally exponentially stable in its class |
| `σ = 3 + 3c/2` | exactly one (`s = 1`, `a₆ = 0`) | not decided (degenerate) |
| `σ > 3 + 3c/2` | exactly three | symmetric one linearly unstable; outer two locally exponentially stable in their class (all `c`, `σ`) |

`σ − (3 + 3c/2) = (s − 1)(3 + 3e/2)` on the symmetric branch (`two_slice_threshold`), so the
threshold is a pitchfork. Open: slices with `E_tot ≠ F_tot`; other rates; nonlinear instability
of the middle state and basins of attraction.

**Outer states (2026-11-28, `Design/TwoSiteOuterStability.lean`).** On the asymmetric branch
(`S₀ = r`, `S₁ = 1`, `S₂ = 1/r`, `E = c/(2 + 2r)`) the restricted Jacobian has `1/r` entries; `r` times
it, `twoSB r E`, is polynomial, and scaling by `r > 0` preserves the Hurwitz property. Its
characteristic polynomial has `b₆ = 288E²(r − 1)²(r + 1)²r⁵` (positive iff `r ≠ 1`) and Hurwitz
determinants with 20, 56, 109, 168 terms, all with positive coefficients. Hence both outer states
are locally exponentially stable within their class for every `c > 0`, `σ > 3 + 3c/2`
(`two_slice_outer_classStable`), and `two_slice_bistable`: two stable states and one unstable in
every class of the slice beyond the threshold.

## Unequal enzyme totals (2026-11-28, `LeanTheory/Design/TwoSiteUnequal.lean`)

At the witness rates a steady state is `(S₀, F, r)` with `r = E/F`, `S₁ = rS₀`, `S₂ = r²S₀`. Eliminating
`S₀` and `F` gives the feasibility relation `S₀ r G(r) = F_tot r − E_tot`,
`G = (2E_tot − F_tot) r + (E_tot − 2F_tot)`, and a quartic `Q(r) = A(r) + S_tot B(r)` with
`B = −2r(r − 1)G` (cofactor identity checked by `linear_combination`). Endpoint values:
`Q(0) = 2E_tot`, `Q(1) = −9(E_tot − F_tot)²`, `Q(E_tot/F_tot) = −4E_tot S_tot (E_tot − F_tot)²(E_tot + F_tot)/F_tot³`.

- **`F_tot ≥ 2E_tot`**: `G < 0`, so feasibility is exactly `r ∈ (0, E_tot/F_tot)`. Two roots would give
  `(r − s)H(r, s) = Q(r)B(s) − Q(s)B(r) = 0`; after `F_tot = E_tot(2 + m)`, `r = u/((1 + u)(2 + m))`,
  the numerator of `H` has 175 positive coefficients, so `H > 0`. Existence by the IVT. The
  kinase–phosphatase symmetry `twoSwap` covers `E_tot ≥ 2F_tot`. Result
  `two_totals_existsUnique`.
- **`E_tot < F_tot < 2E_tot`** (`Design/TwoSiteRatio.lean`): feasible set `(0, E_tot/F_tot) ∪ (ρ₁, ∞)`,
  `ρ₁ = (2F_tot − E_tot)/(2E_tot − F_tot) > 1`, with
  `Q(ρ₁)(2E_tot − F_tot)⁴ = 36(E_tot − F_tot)²(E_tot + F_tot)(E_tot² − E_tot F_tot + F_tot²) > 0`. On
  `(ρ₁, ∞)` the `S_tot`-coefficient `B` is negative, so `Q` decreases in `S_tot`. If `Q(r*) < 0` for
  some `r* > ρ₁`, the IVT on `[0, E_tot/F_tot]`, `[ρ₁, r*]`, `[r*, R]` (Cauchy bound `R`) gives three
  feasible roots, each a steady state (`twoStateOf_totals`). This holds for all large `S_tot`, so
  **the ratio 2 is sharp** (`two_monostable_iff`). The threshold is
  `S_tot* = inf_{r > ρ₁} −A(r)/B(r)` (numerically 52.5 at ratio 1.5; it blows up as the ratio → 2).

**At most three** (`Design/TwoSiteCount.lean`): for `E_tot ≠ F_tot` a steady state is determined by
`r = E/F` (`two_totals_eq_of_ratio`: `G(r) = 0` would force `F_tot r = E_tot` and then
`E_tot = F_tot`). For `E_tot < F_tot < 2E_tot` the quartic has a root in the infeasible gap
`(E_tot/F_tot, ρ₁)`, so four steady states would give five distinct roots of a quartic
(`quartic_five_roots`, Mathlib `card_le_degree_of_subset_roots`). Other ratios: uniqueness, the
slice classification and the symmetry.

**Stability for all totals** (`Design/TwoSiteStability.lean`). At a steady state `(S₀, r, F) = (a, r, F)`
the restricted Jacobian `twoRS a r F` has Hurwitz determinants `Δ₂, …, Δ₅` with 38, 167, 513 and 1054
terms, **all positive** for every positive state, and constant coefficient `a₆ = 144F²K`,
`K = (1 + r + r²)(1 − 3a²r²) + 2a(1 + r − r² + r³ + r⁴) + 3Fr(1 + r)(1 − ar)`. So stability is
decided by the sign of `K` alone; `K` is swap-invariant up to `r⁻²`. `F_tot ≥ 2E_tot` ⇔
`r(2 + 3a) ≤ 1` and `E_tot ≥ 2F_tot` ⇔ `2 + 3ar² ≤ r`; both force `K > 0`.

**Converse** (`Design/TwoSiteInstability.lean`): if `K ≤ 0` the real characteristic polynomial is
`≤ 0` at `0` and positive at `1 − a₆` (as `a₁, …, a₅ > 0`), so the IVT gives a real eigenvalue `≥ 0`.
Hence **Hurwitz iff `K > 0`** for every positive steady state with any totals
(`two_totals_isHurwitz_iff`).

**Middle state unstable** (`Design/TwoSiteMiddle.lean`). With the totals written in `(a, r, F)`,
`G(r)·K = (r + 1)·Q′(r)` is a polynomial identity (`twoKs_mul_G`), so the sign of `K` is the sign of
`G·Q′` at the root. Three feasible roots `s₁ < s₂ < s₃` and the infeasible root `r₀` in the gap are
all four roots; Vieta (`quartic_vieta`, from "a cubic with four roots vanishes") gives
`Q′(sᵢ) = 2F_tot ∏_{j≠i}(sᵢ − xⱼ)`. The sign `Q(E_tot/F_tot) < 0` forces an odd number of feasible
roots below `E_tot/F_tot`: one (`s₁ < ρ₀ < r₀ < ρ₁ < s₂ < s₃`) or three (`s₃ < ρ₀ < r₀`). In both
cases `K(s₁) > 0`, `K(s₂) < 0`, `K(s₃) > 0`. `E_tot > F_tot` by the swap, which preserves the sign of
`K` and reverses the order.

**Below the threshold** (`Design/TwoSiteBelow.lean`). For `E_tot < F_tot < 2E_tot`: at most one feasible
root below `E_tot/F_tot` (cross certificate `H > 0` there: 139 positive coefficients after
`F_tot = E_tot(2 + m)/(1 + m)`, `r = u/((1 + u)k)`), and no root past `ρ₁` when
`S_tot ≤ 3 + 3E_tot/2` (`Q` decreases in `S_tot` there; at that value, with `F_tot = E_tot(1 + 2q)/(1 + q)`,
`ρ₁ = 1 + 3q`, `r = 1 + 3q + w`, `(1 + q)²Q` has 26 positive coefficients). With the slice, the
ratio-≥-2 result and the swap: `S_tot ≤ 3 + (3/2)·min(E_tot, F_tot)` ⇒ exactly one steady state, for all
enzyme totals (`two_totals_monostable_small`). Numerically the true threshold for unequal totals is
larger (5.05 vs 4.5 at `E_tot = 1`, `F_tot = 1.01`; 52.5 vs 4.5 at `F_tot = 1.5`).

Open: the exact threshold `S_tot*` in closed form (and the count `2` at it); stability of the unique
low-substrate state for comparable unequal totals; nonlinear instability and basins; other rates;
`n ≥ 3`.
