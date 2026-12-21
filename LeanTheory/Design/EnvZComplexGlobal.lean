/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZComplexPeak

/-! # Global stability with separate weights for removal and ADP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

/-- The kinetic cost of slow removal is paid only on the removal complex. -/
theorem split_time (k : Fin 11 → ℝ) (m E R f γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ) (hs : θ ≤ 1 / 2)
    (ha : γ * Sensor.ratio k ≤ 1)
    (htime' : θ ≤ (k 9 + k 10 + θ * k 9) * cycle (freeze k x hk hx.1)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hX := add_pos (hx.1 0) (hx.1 7)
  have hZ := add_pos hX (hx.1 1)
  have hu : x 0 + x 7 + x 1 ≤ E := by linarith [hx.1 2,hx.1 3,hx.1 5]
  have hpos := (div_pos (hx.1 7) hZ).le.trans hd
  have h₇ := ((div_le_iff₀ hZ).mp hd).trans (mul_le_mul_of_nonneg_left hu hpos)
  have hh : x 7 ≤ E / 2 := by linarith [mul_le_mul_of_nonneg_right hs hE.le]
  have hγ : 0 ≤ γ := by
    rcases hg with h|h
    · rw [h]; norm_num
    exact (div_pos hX hZ).le.trans h
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hsign : Sensor.ratio k * (x 0 + x 7) ≤ x 6 := by
    have hb : x 0 + x 7 ≤ 2 * γ * E := by
      rcases hg with h|h
      · rw [h]; linarith [hx.1 1]
      linarith only [((div_le_iff₀ hZ).mp h).trans (mul_le_mul_of_nonneg_left hu hγ),hX]
    linarith only [mul_le_mul_of_nonneg_left hb hα.le,mul_le_mul_of_nonneg_right ha hE.le,
      lo,hf,hR,hh,hE]
  obtain ⟨l⟩ := occupied_potential k m E R x hk hm hx hsign
  let q := freeze k x hk hx.1
  obtain ⟨hw,htime,_⟩ := accounting l
  have hβ : γ ≤ 1 / competition q := (le_div_iff₀ hα).mpr ha
  have hl := (l.bounds (hk 10).le).1
  have hcap : l.rate * cycle q ≤ 1 := by
    have hw' : 0 ≤ waiting q := (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le
    change l.rate * (cycle q + waiting q) + 1 / competition q * l.a = 1 at htime
    linarith only [htime,mul_nonneg l.nonneg hw',mul_nonneg (hγ.trans hβ) hl]
  have hcost : θ * l.extra ≤ l.rate * cycle q := by
    have hT : 0 ≤ cycle q := (add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
      (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)).le
    unfold Potential.extra
    rw [mul_max_of_nonneg _ _ hpos,mul_zero]
    apply max_le (mul_nonneg l.nonneg hT)
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ q.hK]
    change θ * (k 10 + l.rate) ≤ (l.rate * cycle q + θ) * (k 9 + k 10)
    linarith only [mul_le_mul_of_nonneg_left htime' l.nonneg,
      mul_le_mul_of_nonneg_left hcap (mul_nonneg hpos (hk 9).le)]
  let z := 2 * (γ * l.a + θ * l.extra)
  have hgap : z + 2 * (1 + l.p - l.rate / k 7) ≤ 2 := by
    change z + 2 * (1 + l.p - l.rate / q.J) ≤ 2
    rw [hw]
    change l.rate * (cycle q + waiting q) + 1 / competition q * l.a = 1 at htime
    unfold z
    linarith only [hcost,htime,mul_le_mul_of_nonneg_right hβ hl]
  have hd' : 0 ≤ l.extra := le_max_left _ _
  have hz : 0 ≤ z := by unfold z; positivity
  apply centered_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ l z hz _ _
    (share_of_width k m E R x hk hm hx l z hgap (by linarith [hx.1 2,hx.1 3,hx.1 7]))
  · intro S hS hb y hy'
    have hw' : 0 ≤ 1 + l.p - l.rate / k 7 := by
      change 0 ≤ 1 + l.p - l.rate / q.J
      rw [hw]
      exact mul_nonneg l.nonneg (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le
    have hcost' : γ * l.a + θ * l.extra ≤ 1 := by unfold z at hgap; linarith only [hgap,hw']
    exact (split_peak k m E R γ θ x hk hm hE hx tx l (by linarith)
      (by linarith [hx.1 7]) hg hd hcost' S hS hb y hy').2
  · right; left; right
    rw [max_eq_left (sub_nonpos.mpr hh),zero_div,mul_zero,sub_zero]
    unfold z
    rcases hg with h|h
    · right
      rw [h]
      linarith only [mul_le_mul_of_nonneg_left h₇ hd']
    left
    have h₀ := ((div_le_iff₀ hZ).mp h).trans (mul_le_mul_of_nonneg_left hu hγ)
    linarith only [mul_le_mul_of_nonneg_left h₇ hd',mul_le_mul_of_nonneg_left h₀ hl]

/-- A single pair of comparisons with both conditional fractions capped at one half. -/
theorem split_global (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) * Sensor.ratio k ≤ 1)
    (hd : let θ := min (1 / 2) (x 7 / (x 0 + x 7 + x 1))
          θ * ceiling (k 2) (k 3) (k 4) (k 7) ≤ k 9 + k 10 + θ * k 9) :
    Cut.ClassGlobal k m E R := by
  let γ := min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1))
  let θ := x 7 / (x 0 + x 7 + x 1)
  have hγ : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ := by
    unfold γ
    rcases le_total (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) with h|h
    · exact .inl (min_eq_left h)
    exact .inr (min_eq_right h).symm.le
  change min (1 / 2) θ * _ ≤ _ + min (1 / 2) θ * _ at hd
  rcases le_total θ (1 / 2) with h|h
  · rw [min_eq_right h] at hd
    apply split_time k m E R f γ θ x hk hm hE hx tx hR hf hf₀ hf₁ hγ le_rfl h ha
    have hc := hk 2
    have hd' := hk 3
    have hf' := hk 4
    have hj := hk 7
    unfold ceiling at hd
    simp only [cycle,freeze]
    field_simp at hd ⊢
    linarith only [hd]
  rw [min_eq_left h] at hd
  have hl := h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (hx.1 0).le)
    (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)).le)
  rw [min_eq_left hl] at ha
  exact alternatives k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ (by linarith only [ha])
    (.inr (by linarith only [hd]))

/-- Weak substrate binding can compensate for slow complex exit.
No sensor distribution measurement is required. -/
theorem weak_capture (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k ≤ 2 ∨ adpFraction k m (f * R) * Sensor.ratio k ≤ 1)
    (hd : ceiling (k 2) (k 3) (k 4) (k 7) * (k 8 * (f * R)) ≤
      (k 9 + k 10) * (k 9 + k 10 + m + k 8 * (f * R)) + k 9 * (k 8 * (f * R))) :
    Cut.ClassGlobal k m E R := by
  have hy : x 6 ≤ f * R := by linarith [hx.1 7]
  have hp := (hx.1 6).trans_le hy
  have hr : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have ha' := hk 0
  have hb := hk 1
  have hn := hk 9
  have ho := hk 10
  have hk' := hk 8
  have hy' := hx.1 6
  apply split_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁
  · rcases ha with h|h
    · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans
      linarith
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ hr.le
    rw [← stock_identity k m E R x hk hm hx]
    unfold adpFraction
    dsimp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hy
      (show 0 ≤ k 1 * k 8 * k 0 * (k 9 + k 10 + m) by positivity)]
  let θ := min (1 / 2) (x 7 / (x 0 + x 7 + x 1))
  let H := k 8 * (f * R)
  let Q := k 9 + k 10 + m
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  have hh := hx.2 7
  norm_num [envz_field] at hh
  have hQ : 0 < Q + H := by unfold Q H; positivity
  have hZ := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  have ht : 0 ≤ θ := le_min (by norm_num) (div_pos (hx.1 7) hZ).le
  have hθ : θ * (Q + H) ≤ H := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hZ]
    unfold Q H
    linarith only [hh,mul_le_mul_of_nonneg_left hy (mul_pos hk' (hx.1 0)).le,
      mul_pos (mul_pos hk' hp) (hx.1 1)]
  change θ * ν ≤ k 9 + k 10 + θ * k 9
  change ν * H ≤ (k 9 + k 10) * (Q + H) + k 9 * H at hd
  rcases le_total ν (k 9) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h ht,hn,ho]
  apply le_of_mul_le_mul_right _ hQ
  linarith only [hd,mul_le_mul_of_nonneg_left hθ (sub_nonneg.mpr h)]

end LeanTheory.CRN.Design.Critical.Damping
