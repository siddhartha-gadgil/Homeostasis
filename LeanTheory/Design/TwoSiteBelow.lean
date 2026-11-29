/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.TwoSiteMiddle

/-!
# Two-site phosphorylation below the substrate threshold (notes N-010, Q-2)

At the witness rates `twoK`, **every class with `S_tot ≤ 3 + (3/2)·min(E_tot, F_tot)` has exactly
one positive steady state** (`two_totals_monostable_small`), for all enzyme totals. The bound is
sharp for `E_tot = F_tot` (the slice threshold `3 + 3c/2`); numerically the true threshold is
larger for unequal totals (5.05 vs 4.5 at `E_tot = 1`, `F_tot = 1.01`).

For `E_tot < F_tot < 2E_tot` the feasible ratios `r = E/F` lie in `(0, E_tot/F_tot)` or `(ρ₁, ∞)`:

* **at most one root in the low interval** (`twoQ_root_unique_mid`): two roots would give
  `(r − s)H(r, s) = 0`, but `H > 0` there (`twoH_pos_mid`): after `F_tot = E_tot(2 + m)/(1 + m)`,
  `r = u/((1 + u)k)` (`k = F_tot/E_tot`) its numerator has **139 positive coefficients**;
* **no root in the high interval** when `S_tot ≤ 3 + 3E_tot/2` (`twoQ_pos_high`): `Q` decreases in
  `S_tot` there, and at `S_tot = 3 + 3E_tot/2`, with `F_tot = E_tot(1 + 2q)/(1 + q)` (so
  `ρ₁ = 1 + 3q`) and `r = 1 + 3q + w`, `(1 + q)²Q` has **26 positive coefficients**.

Existence is the intermediate value theorem on the low interval. The remaining cases:
`E_tot = F_tot` (the slice), ratio `≥ 2` (`two_totals_existsUnique`), and `E_tot > F_tot` (the
swap).

Label: exact, idealized; witness rates `twoK`; all totals.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.CRN.Design

open Matrix ReactionNetwork Set

/-- Part 0 of the numerator of `twoH` on the low interval (positive coefficients). -/
def twoHmid_0 (Et m u v : ℝ) : ℝ :=
  96 * u ^ 3 * v ^ 3 * Et ^ 3 * m ^ 3 + 480 * u ^ 3 * v ^ 3 * Et ^ 3 * m ^ 2 + 792 * u ^ 3 * v ^ 3
    * Et ^ 3 * m + 432 * u ^ 3 * v ^ 3 * Et ^ 3 + 48 * u ^ 3 * v ^ 3 * Et ^ 2 * m ^ 3 + 216 * u ^
    3 * v ^ 3 * Et ^ 2 * m ^ 2 + 328 * u ^ 3 * v ^ 3 * Et ^ 2 * m + 168 * u ^ 3 * v ^ 3 * Et ^ 2 +
    24 * u ^ 3 * v ^ 2 * Et ^ 3 * m ^ 4 + 300 * u ^ 3 * v ^ 2 * Et ^ 3 * m ^ 3 + 1116 * u ^ 3 * v
    ^ 2 * Et ^ 3 * m ^ 2 + 1656 * u ^ 3 * v ^ 2 * Et ^ 3 * m + 864 * u ^ 3 * v ^ 2 * Et ^ 3 + 48 *
    u ^ 3 * v ^ 2 * Et ^ 2 * m ^ 4 + 360 * u ^ 3 * v ^ 2 * Et ^ 2 * m ^ 3 + 1008 * u ^ 3 * v ^ 2 *
    Et ^ 2 * m ^ 2 + 1248 * u ^ 3 * v ^ 2 * Et ^ 2 * m + 576 * u ^ 3 * v ^ 2 * Et ^ 2 + 24 * u ^ 3
    * v * Et ^ 3 * m ^ 4 + 204 * u ^ 3 * v * Et ^ 3 * m ^ 3 + 636 * u ^ 3 * v * Et ^ 3 * m ^ 2 +
    864 * u ^ 3 * v * Et ^ 3 * m + 432 * u ^ 3 * v * Et ^ 3 + 48 * u ^ 3 * v * Et ^ 2 * m ^ 4 +
    360 * u ^ 3 * v * Et ^ 2 * m ^ 3 + 1008 * u ^ 3 * v * Et ^ 2 * m ^ 2 + 1248 * u ^ 3 * v * Et ^
    2 * m + 576 * u ^ 3 * v * Et ^ 2 + 16 * u ^ 3 * Et ^ 2 * m ^ 4 + 120 * u ^ 3 * Et ^ 2 * m ^ 3
    + 336 * u ^ 3 * Et ^ 2 * m ^ 2 + 416 * u ^ 3 * Et ^ 2 * m + 192 * u ^ 3 * Et ^ 2 + 24 * u ^ 2
    * v ^ 3 * Et ^ 3 * m ^ 4 + 300 * u ^ 2 * v ^ 3 * Et ^ 3 * m ^ 3

/-- Part 1 of the numerator of `twoH` on the low interval (positive coefficients). -/
def twoHmid_1 (Et m u v : ℝ) : ℝ :=
  1116 * u ^ 2 * v ^ 3 * Et ^ 3 * m ^ 2 + 1656 * u ^ 2 * v ^ 3 * Et ^ 3 * m + 864 * u ^ 2 * v ^ 3
    * Et ^ 3 + 48 * u ^ 2 * v ^ 3 * Et ^ 2 * m ^ 4 + 360 * u ^ 2 * v ^ 3 * Et ^ 2 * m ^ 3 + 1008 *
    u ^ 2 * v ^ 3 * Et ^ 2 * m ^ 2 + 1248 * u ^ 2 * v ^ 3 * Et ^ 2 * m + 576 * u ^ 2 * v ^ 3 * Et
    ^ 2 + 6 * u ^ 2 * v ^ 2 * Et ^ 3 * m ^ 5 + 120 * u ^ 2 * v ^ 2 * Et ^ 3 * m ^ 4 + 846 * u ^ 2
    * v ^ 2 * Et ^ 3 * m ^ 3 + 2556 * u ^ 2 * v ^ 2 * Et ^ 3 * m ^ 2 + 3456 * u ^ 2 * v ^ 2 * Et ^
    3 * m + 1728 * u ^ 2 * v ^ 2 * Et ^ 3 + 48 * u ^ 2 * v ^ 2 * Et ^ 2 * m ^ 5 + 504 * u ^ 2 * v
    ^ 2 * Et ^ 2 * m ^ 4 + 2144 * u ^ 2 * v ^ 2 * Et ^ 2 * m ^ 3 + 4572 * u ^ 2 * v ^ 2 * Et ^ 2 *
    m ^ 2 + 4852 * u ^ 2 * v ^ 2 * Et ^ 2 * m + 2040 * u ^ 2 * v ^ 2 * Et ^ 2 + 6 * u ^ 2 * v * Et
    ^ 3 * m ^ 5 + 96 * u ^ 2 * v * Et ^ 3 * m ^ 4 + 546 * u ^ 2 * v * Et ^ 3 * m ^ 3 + 1440 * u ^
    2 * v * Et ^ 3 * m ^ 2 + 1800 * u ^ 2 * v * Et ^ 3 * m + 864 * u ^ 2 * v * Et ^ 3 + 48 * u ^ 2
    * v * Et ^ 2 * m ^ 5 + 532 * u ^ 2 * v * Et ^ 2 * m ^ 4 + 2312 * u ^ 2 * v * Et ^ 2 * m ^ 3 +
    4940 * u ^ 2 * v * Et ^ 2 * m ^ 2 + 5200 * u ^ 2 * v * Et ^ 2 * m + 2160 * u ^ 2 * v * Et ^ 2
    + 20 * u ^ 2 * Et ^ 2 * m ^ 5 + 212 * u ^ 2 * Et ^ 2 * m ^ 4 + 888 * u ^ 2 * Et ^ 2 * m ^ 3

/-- Part 2 of the numerator of `twoH` on the low interval (positive coefficients). -/
def twoHmid_2 (Et m u v : ℝ) : ℝ :=
  1840 * u ^ 2 * Et ^ 2 * m ^ 2 + 1888 * u ^ 2 * Et ^ 2 * m + 768 * u ^ 2 * Et ^ 2 + 24 * u * v ^
    3 * Et ^ 3 * m ^ 4 + 204 * u * v ^ 3 * Et ^ 3 * m ^ 3 + 636 * u * v ^ 3 * Et ^ 3 * m ^ 2 + 864
    * u * v ^ 3 * Et ^ 3 * m + 432 * u * v ^ 3 * Et ^ 3 + 48 * u * v ^ 3 * Et ^ 2 * m ^ 4 + 360 *
    u * v ^ 3 * Et ^ 2 * m ^ 3 + 1008 * u * v ^ 3 * Et ^ 2 * m ^ 2 + 1248 * u * v ^ 3 * Et ^ 2 * m
    + 576 * u * v ^ 3 * Et ^ 2 + 6 * u * v ^ 2 * Et ^ 3 * m ^ 5 + 96 * u * v ^ 2 * Et ^ 3 * m ^ 4
    + 546 * u * v ^ 2 * Et ^ 3 * m ^ 3 + 1440 * u * v ^ 2 * Et ^ 3 * m ^ 2 + 1800 * u * v ^ 2 * Et
    ^ 3 * m + 864 * u * v ^ 2 * Et ^ 3 + 48 * u * v ^ 2 * Et ^ 2 * m ^ 5 + 532 * u * v ^ 2 * Et ^
    2 * m ^ 4 + 2312 * u * v ^ 2 * Et ^ 2 * m ^ 3 + 4940 * u * v ^ 2 * Et ^ 2 * m ^ 2 + 5200 * u *
    v ^ 2 * Et ^ 2 * m + 2160 * u * v ^ 2 * Et ^ 2 + 6 * u * v * Et ^ 3 * m ^ 5 + 72 * u * v * Et
    ^ 3 * m ^ 4 + 342 * u * v * Et ^ 3 * m ^ 3 + 804 * u * v * Et ^ 3 * m ^ 2 + 936 * u * v * Et ^
    3 * m + 432 * u * v * Et ^ 3 + 80 * u * v * Et ^ 2 * m ^ 5 + 800 * u * v * Et ^ 2 * m ^ 4 +
    3192 * u * v * Et ^ 2 * m ^ 3 + 6352 * u * v * Et ^ 2 * m ^ 2

/-- Part 3 of the numerator of `twoH` on the low interval (positive coefficients). -/
def twoHmid_3 (Et m u v : ℝ) : ℝ :=
  6304 * u * v * Et ^ 2 * m + 2496 * u * v * Et ^ 2 + 4 * u * Et ^ 2 * m ^ 6 + 72 * u * Et ^ 2 * m
    ^ 5 + 476 * u * Et ^ 2 * m ^ 4 + 1568 * u * Et ^ 2 * m ^ 3 + 2784 * u * Et ^ 2 * m ^ 2 + 2560
    * u * Et ^ 2 * m + 960 * u * Et ^ 2 + 16 * v ^ 3 * Et ^ 2 * m ^ 4 + 120 * v ^ 3 * Et ^ 2 * m ^
    3 + 336 * v ^ 3 * Et ^ 2 * m ^ 2 + 416 * v ^ 3 * Et ^ 2 * m + 192 * v ^ 3 * Et ^ 2 + 20 * v ^
    2 * Et ^ 2 * m ^ 5 + 212 * v ^ 2 * Et ^ 2 * m ^ 4 + 888 * v ^ 2 * Et ^ 2 * m ^ 3 + 1840 * v ^
    2 * Et ^ 2 * m ^ 2 + 1888 * v ^ 2 * Et ^ 2 * m + 768 * v ^ 2 * Et ^ 2 + 4 * v * Et ^ 2 * m ^ 6
    + 72 * v * Et ^ 2 * m ^ 5 + 476 * v * Et ^ 2 * m ^ 4 + 1568 * v * Et ^ 2 * m ^ 3 + 2784 * v *
    Et ^ 2 * m ^ 2 + 2560 * v * Et ^ 2 * m + 960 * v * Et ^ 2 + 4 * Et ^ 2 * m ^ 6 + 52 * Et ^ 2 *
    m ^ 5 + 280 * Et ^ 2 * m ^ 4 + 800 * Et ^ 2 * m ^ 3 + 1280 * Et ^ 2 * m ^ 2 + 1088 * Et ^ 2 *
    m + 384 * Et ^ 2

/-- The numerator of `twoH` after `F_tot = E_tot (2 + m)/(1 + m)`, `r = u/((1 + u)k)`,
`s = v/((1 + v)k)`, `k = (2 + m)/(1 + m)`: 139 terms, all positive. -/
def twoHmid (Et m u v : ℝ) : ℝ :=
  twoHmid_0 Et m u v
    + twoHmid_1 Et m u v
    + twoHmid_2 Et m u v
    + twoHmid_3 Et m u v

/-- `(1 + q)²` times the quartic at `S_tot = 3 + 3E_tot/2`, `F_tot = E_tot (1 + 2q)/(1 + q)`,
`r = 1 + 3q + w`: 26 terms, all positive. -/
def twoQhigh (Et q w : ℝ) : ℝ :=
  4 * w ^ 4 * Et * q ^ 2 + 6 * w ^ 4 * Et * q + 2 * w ^ 4 * Et + 3 * w ^ 3 * Et ^ 2 * q + 48 * w ^
    3 * Et * q ^ 3 + 86 * w ^ 3 * Et * q ^ 2 + 38 * w ^ 3 * Et * q + 18 * w ^ 2 * Et ^ 2 * q ^ 2 +
    6 * w ^ 2 * Et ^ 2 * q + 216 * w ^ 2 * Et * q ^ 4 + 450 * w ^ 2 * Et * q ^ 3 + 270 * w ^ 2 *
    Et * q ^ 2 + 36 * w ^ 2 * Et * q + 27 * w * Et ^ 2 * q ^ 3 + 18 * w * Et ^ 2 * q ^ 2 + 3 * w *
    Et ^ 2 * q + 432 * w * Et * q ^ 5 + 1026 * w * Et * q ^ 4 + 810 * w * Et * q ^ 3 + 240 * w *
    Et * q ^ 2 + 24 * w * Et * q + 324 * Et * q ^ 6 + 864 * Et * q ^ 5 + 864 * Et * q ^ 4 + 396 *
    Et * q ^ 3 + 72 * Et * q ^ 2

set_option maxHeartbeats 8000000 in
-- clearing denominators in a degree-8 polynomial identity
/-- `twoH` on the low interval after the substitution, with denominators cleared. -/
theorem twoH_subst_mid (Et m u v : ℝ) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) :
    twoH Et (Et * ((2 + m) / (1 + m))) (u / ((1 + u) * ((2 + m) / (1 + m))))
        (v / ((1 + v) * ((2 + m) / (1 + m)))) *
      ((1 + m) * (2 + m) ^ 5 * (1 + u) ^ 3 * (1 + v) ^ 3) = twoHmid Et m u v := by
  have h1 : (2 + m) ≠ 0 := by positivity
  have h1' : (1 + m) ≠ 0 := by positivity
  have h2 : (1 + u) ≠ 0 := by positivity
  have h3 : (1 + v) ≠ 0 := by positivity
  unfold twoH twoHmid twoHmid_0 twoHmid_1 twoHmid_2 twoHmid_3
  field_simp
  ring

/-- **`H > 0` on the low interval** for `E_tot < F_tot < 2E_tot`. -/
theorem twoH_pos_mid {Et Ft r s : ℝ} (hE : 0 < Et) (h1 : Et < Ft) (h2 : Ft < 2 * Et)
    (hr : 0 < r) (hrE : Ft * r < Et) (hs : 0 < s) (hsE : Ft * s < Et) : 0 < twoH Et Ft r s := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ Ft = Et * ((2 + m) / (1 + m)) := by
    refine ⟨(2 * Et - Ft) / (Ft - Et), div_pos (by linarith) (by linarith), ?_⟩
    have hFE : Ft - Et ≠ 0 := by intro h; linarith
    have e2 : 2 + (2 * Et - Ft) / (Ft - Et) = Ft / (Ft - Et) := by field_simp; ring
    have e1 : 1 + (2 * Et - Ft) / (Ft - Et) = Et / (Ft - Et) := by field_simp; ring
    rw [e2, e1, div_div_div_cancel_right₀ hFE]
    field_simp
  set k := (2 + m) / (1 + m) with hk
  have hk0 : 0 < k := by positivity
  have hr1 : 0 < 1 - k * r := by
    have : Et * (k * r) < Et * 1 := by nlinarith
    have := lt_of_mul_lt_mul_left this hE.le
    linarith
  have hs1 : 0 < 1 - k * s := by
    have : Et * (k * s) < Et * 1 := by nlinarith
    have := lt_of_mul_lt_mul_left this hE.le
    linarith
  obtain ⟨Dr, hDr, hDrdef⟩ : ∃ D, 0 < D ∧ D = 1 - k * r := ⟨_, hr1, rfl⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ r = u / ((1 + u) * k) :=
    ⟨k * r / Dr, by positivity, by
      rw [eq_div_iff (by positivity)]; field_simp; rw [hDrdef]; ring⟩
  obtain ⟨Ds, hDs, hDsdef⟩ : ∃ D, 0 < D ∧ D = 1 - k * s := ⟨_, hs1, rfl⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ s = v / ((1 + v) * k) :=
    ⟨k * s / Ds, by positivity, by
      rw [eq_div_iff (by positivity)]; field_simp; rw [hDsdef]; ring⟩
  have key := twoH_subst_mid Et m u v hm hu hv
  have hnum : 0 < twoHmid Et m u v := by
    unfold twoHmid twoHmid_0 twoHmid_1 twoHmid_2 twoHmid_3
    positivity
  have hden : 0 < (1 + m) * (2 + m) ^ 5 * (1 + u) ^ 3 * (1 + v) ^ 3 := by positivity
  by_contra h
  push Not at h
  nlinarith

/-- **At most one feasible root below `E_tot/F_tot`** (`E_tot < F_tot < 2E_tot`). -/
theorem twoQ_root_unique_mid {Et Ft St r s : ℝ} (hE : 0 < Et) (h1 : Et < Ft) (h2 : Ft < 2 * Et)
    (hr : 0 < r) (hrE : Ft * r < Et) (hs : 0 < s) (hsE : Ft * s < Et)
    (hQr : twoQ Et Ft St r = 0) (hQs : twoQ Et Ft St s = 0) : r = s := by
  have h := twoH_cross Et Ft St r s
  rw [hQr, hQs, zero_mul, zero_mul, sub_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact absurd h (twoH_pos_mid hE h1 h2 hr hrE hs hsE).ne'

set_option maxHeartbeats 2000000 in
-- clearing denominators in a quartic identity
/-- The quartic at `S_tot = 3 + 3E_tot/2` past `ρ₁ = 1 + 3q`, with denominators cleared. -/
theorem twoQ_high_subst (Et q w : ℝ) (hq : 0 < q) :
    twoQ Et (Et * (1 + 2 * q) / (1 + q)) (3 + 3 * Et / 2) (1 + 3 * q + w) * (1 + q) ^ 2 =
      twoQhigh Et q w := by
  have : (1 + q) ≠ 0 := by positivity
  unfold twoQ twoQhigh
  field_simp
  ring

/-- **No root past `ρ₁` for small substrate**: for `E_tot < F_tot < 2E_tot` and
`S_tot ≤ 3 + 3E_tot/2`, the quartic is positive on `(ρ₁, ∞)`. -/
theorem twoQ_pos_high {Et Ft St r : ℝ} (hE : 0 < Et) (h1 : Et < Ft) (h2 : Ft < 2 * Et)
    (hSt : St ≤ 3 + 3 * Et / 2) (hr : (2 * Ft - Et) / (2 * Et - Ft) < r) :
    0 < twoQ Et Ft St r := by
  have hd : 0 < 2 * Et - Ft := by linarith
  have hB : twoBq Et Ft r < 0 := by
    have hG : 0 < (2 * Et - Ft) * r + (Et - 2 * Ft) := by
      rw [div_lt_iff₀ hd] at hr; linarith
    have hr1 : 1 < r := by
      have : 1 < (2 * Ft - Et) / (2 * Et - Ft) := by rw [one_lt_div hd]; linarith
      linarith
    unfold twoBq
    have : 0 < r * (r - 1) * ((2 * Et - Ft) * r + (Et - 2 * Ft)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hG
    linarith
  have hQ0 : 0 < twoQ Et Ft (3 + 3 * Et / 2) r := by
    obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ Ft = Et * (1 + 2 * q) / (1 + q) := by
      refine ⟨(Ft - Et) / (2 * Et - Ft), div_pos (by linarith) hd, ?_⟩
      have hd' : 2 * Et - Ft ≠ 0 := hd.ne'
      have ha : 1 + 2 * ((Ft - Et) / (2 * Et - Ft)) = Ft / (2 * Et - Ft) := by
        rw [mul_div_assoc', one_add_div hd']; congr 1; ring
      have hb : 1 + (Ft - Et) / (2 * Et - Ft) = Et / (2 * Et - Ft) := by
        rw [one_add_div hd']; congr 1; ring
      rw [ha, hb, mul_div_assoc', div_div_div_cancel_right₀ hd']
      field_simp
    have hρ : (2 * (Et * (1 + 2 * q) / (1 + q)) - Et) / (2 * Et - Et * (1 + 2 * q) / (1 + q))
        = 1 + 3 * q := by
      have h1 : (1 + q) ≠ 0 := by positivity
      have h3 : 2 * Et - Et * (1 + 2 * q) / (1 + q) = Et / (1 + q) := by field_simp; ring
      have h4 : 2 * (Et * (1 + 2 * q) / (1 + q)) - Et = Et * (1 + 3 * q) / (1 + q) := by
        field_simp; ring
      rw [h3, h4, div_div_div_cancel_right₀ h1]
      field_simp
    rw [hρ] at hr
    obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ r = 1 + 3 * q + w := ⟨r - (1 + 3 * q), by linarith, by ring⟩
    have key := twoQ_high_subst Et q w hq
    have hpos : 0 < twoQhigh Et q w := by unfold twoQhigh; positivity
    have hden : 0 < (1 + q) ^ 2 := by positivity
    by_contra h
    push Not at h
    nlinarith
  rw [twoQ_affine] at hQ0 ⊢
  nlinarith

/-- **Exactly one steady state below the threshold** for `E_tot < F_tot < 2E_tot` and
`0 < S_tot ≤ 3 + 3E_tot/2`. -/
theorem two_totals_existsUnique_mid {Et Ft St : ℝ} (hE : 0 < Et) (h1 : Et < Ft)
    (h2 : Ft < 2 * Et) (hS : 0 < St) (hSt : St ≤ 3 + 3 * Et / 2) :
    ∃! y, TwoTotals Et Ft St y := by
  have hFt : 0 < Ft := by linarith
  have hd : 0 < 2 * Et - Ft := by linarith
  have hne : Et ≠ Ft := by intro h; linarith
  set ρ0 := Et / Ft with hρ0
  have hρ0pos : 0 < ρ0 := by positivity
  have hcont : Continuous fun r => twoQ Et Ft St r := by unfold twoQ; fun_prop
  have q0 : 0 < twoQ Et Ft St 0 := by unfold twoQ; norm_num; exact hE
  have qρ0 : twoQ Et Ft St ρ0 < 0 := by
    have key := twoQ_at_ratio (Et := Et) (St := St) hFt
    have hne' : 0 < (Et - Ft) ^ 2 := by
      have : Et - Ft ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have : 0 < 4 * Et * St * (Et - Ft) ^ 2 * (Et + Ft) := by positivity
    by_contra h
    push Not at h
    have : 0 ≤ twoQ Et Ft St ρ0 * Ft ^ 3 := by positivity
    linarith
  -- every steady state has ratio below `ρ₀`
  have low : ∀ y, TwoTotals Et Ft St y → ∃ r, 0 < r ∧ y 3 / y 4 = r ∧ twoQ Et Ft St r = 0 ∧
      Ft * r < Et := fun y hy => by
    obtain ⟨r, hr, er, qr, fr, -⟩ := hy.ratio_data hne
    refine ⟨r, hr, er, qr, ?_⟩
    rcases lt_trichotomy (Ft * r - Et) 0 with hN | hN | hN
    · linarith
    · rw [hN, zero_mul] at fr; exact absurd fr (lt_irrefl 0)
    · exfalso
      have hG : 0 < (2 * Et - Ft) * r + (Et - 2 * Ft) := by
        by_contra hG
        push Not at hG
        linarith [mul_nonpos_of_nonneg_of_nonpos hN.le hG]
      have hr1 : (2 * Ft - Et) / (2 * Et - Ft) < r := by rw [div_lt_iff₀ hd]; linarith
      have := twoQ_pos_high hE h1 h2 hSt hr1
      linarith
  obtain ⟨r, ⟨r0a, r0b⟩, hq⟩ :=
    intermediate_value_Icc' hρ0pos.le hcont.continuousOn ⟨qρ0.le, q0.le⟩
  change twoQ Et Ft St r = 0 at hq
  have hr : 0 < r := lt_of_le_of_ne r0a (by rintro rfl; linarith)
  have hrlt : r < ρ0 := lt_of_le_of_ne r0b (by rintro rfl; linarith)
  have hrE : Ft * r < Et := by rw [hρ0, lt_div_iff₀ hFt] at hrlt; linarith
  have ha : 0 < (Ft * r - Et) / (r * ((2 * Et - Ft) * r + (Et - 2 * Ft))) := by
    have hG : (2 * Et - Ft) * r + (Et - 2 * Ft) < 0 := by nlinarith
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hr hG)
  have hy := twoStateOf_totals hFt hr ha hq
  refine ⟨_, hy, fun y' hy' => ?_⟩
  obtain ⟨r1, hr1, e1, q1, l1⟩ := low y' hy'
  obtain ⟨r2, hr2, e2, q2, l2⟩ := low _ hy
  have hrr := twoQ_root_unique_mid hE h1 h2 hr1 l1 hr2 l2 q1 q2
  apply two_totals_eq_of_ratio hne hy' hy
  have p1 := hy'.1.1 4
  have p2 := hy.1.1 4
  rw [div_eq_iff p1.ne'] at e1
  rw [div_eq_iff p2.ne'] at e2
  rw [e1, e2, hrr]
  ring

/-- `∃!` transfers along the kinase–phosphatase swap. -/
theorem TwoTotals.existsUnique_swap {Et Ft St : ℝ} (h : ∃! y, TwoTotals Ft Et St y) :
    ∃! y, TwoTotals Et Ft St y := by
  obtain ⟨y, hy, huniq⟩ := h
  refine ⟨twoSwap y, by simpa using hy.swap, fun y' hy' => ?_⟩
  rw [← twoSwap_twoSwap y', huniq _ hy'.swap]

/-- **Monostability for small substrate totals, for all enzyme totals**: at the witness rates,
if `0 < S_tot ≤ 3 + (3/2)·min(E_tot, F_tot)`, the class has exactly one positive steady state. -/
theorem two_totals_monostable_small {Et Ft St : ℝ} (hE : 0 < Et) (hF : 0 < Ft) (hS : 0 < St)
    (h : St ≤ 3 + 3 * min Et Ft / 2) : ∃! y, TwoTotals Et Ft St y := by
  rcases lt_trichotomy Et Ft with hlt | heq | hgt
  · rw [min_eq_left hlt.le] at h
    by_cases h2 : Ft < 2 * Et
    · exact two_totals_existsUnique_mid hE hlt h2 hS h
    · exact two_totals_existsUnique hE hF hS (Or.inl (by linarith))
  · subst heq
    rw [min_self] at h
    rw [twoTotals_eq_slice]
    exact two_slice_existsUnique hE hS h
  · rw [min_eq_right hgt.le] at h
    apply TwoTotals.existsUnique_swap
    by_cases h2 : Et < 2 * Ft
    · exact two_totals_existsUnique_mid hF hgt h2 hS h
    · exact two_totals_existsUnique hF hE hS (Or.inl (by linarith))

end LeanTheory.CRN.Design
