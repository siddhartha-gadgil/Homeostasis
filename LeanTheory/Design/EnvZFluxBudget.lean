/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStockCycle

/-! # A stability test from stationary fluxes and sensor distribution -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters

/-- The ADP stock factor at equilibrium is a conditional occupancy. -/
theorem stock_identity (k : Fin 11 → ℝ) (m E R : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x) :
    adpFraction k m (x 6) = (x 0 + x 7) / (x 0 + x 7 + x 1) := by
  have h₀ := hx.2 0
  have h₇ := hx.2 7
  norm_num [envz_field] at h₀ h₇
  have ha := hk 0
  have hb := hk 1
  have hn := hk 9
  have ho := hk 10
  have h := hk 8
  have hy := hx.1 6
  have hX := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  have he : k 1 * x 1 = k 0 * x 0 + m * (x 0 + x 7) := by linarith only [h₀,h₇]
  unfold adpFraction
  dsimp
  rw [div_eq_div_iff (by positivity) hX.ne']
  linarith only [congrArg (fun z => z * (k 9 + k 10 + m + k 8 * x 6)) he,
    congrArg (fun z => k 0 * z) h₇]

/-- Accounting for the three sensor states that incur unavoidable residence time. -/
theorem flux_time (k : Fin 11 → ℝ) (m E R P : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hp : k 7 * x 5 + m * (x 2 + x 3 + x 5) ≤ P) :
    productive k * x 1 ≤ P ∧ x 1 + x 2 + x 5 ≤ P * cycle (freeze k x hk hx.1) := by
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have hc := hk 2
  have hd := hk 3
  have hf := hk 4
  have hj := hk 7
  have ht : k 4 * x 2 ≤ P := by
    linarith only [hp,h₃,h₅,mul_nonneg hm (hx.1 2).le]
  have hj' : k 7 * x 5 ≤ P := by
    linarith only [hp,mul_nonneg hm (add_pos (add_pos (hx.1 2) (hx.1 3)) (hx.1 5)).le]
  have hq : productive k * x 1 ≤ P := by
    unfold productive
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos hd hf)]
    have hb : (k 4 + m) * x 2 ≤ P := by linarith only [hp,h₃,h₅]
    linarith only [congrArg (fun z => z * k 4) h₂,
      mul_le_mul_of_nonneg_right hb (add_pos hd hf).le,
      mul_nonneg (mul_nonneg hm (hx.1 2).le) hd.le]
  refine ⟨hq,?_⟩
  have hq' := (le_div_iff₀ (show 0 < productive k by unfold productive; positivity)).mpr
    (show x 1 * productive k ≤ P by rwa [mul_comm])
  have ht' := (le_div_iff₀ hf).mpr (show x 2 * k 4 ≤ P by rwa [mul_comm])
  have hj'' := (le_div_iff₀ hj).mpr (show x 5 * k 7 ≤ P by rwa [mul_comm])
  apply (add_le_add (add_le_add hq' ht') hj'').trans_eq
  simp only [cycle,freeze,productive]
  field_simp
  ring


/-- A weighted turnover test with a choice between the universal half
and the conditional occupancy of the ADP pool. -/
theorem weighted_turnover (k : Fin 11 → ℝ) (m E R f γ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hg : γ = 1 / 2 ∨ adpFraction k m (x 6) ≤ γ ∧ γ ≤ 1 / 2)
    (ha : γ * productive k ≤ k 1)
    (hd : γ ≤ (k 9 + k 10 + γ * k 9) * cycle (freeze k x hk hx.1)) :
    Cut.ClassGlobal k m E R := by
  have hb := hk 1
  have hc := hk 2
  have hd' := hk 3
  have hf' := hk 4
  have hj := hk 7
  have ha' : γ * Sensor.ratio k ≤ 1 := by
    unfold Sensor.ratio
    unfold productive at ha
    field_simp at ha ⊢
    linarith only [ha]
  rcases hg with h|⟨hg,hg'⟩
  · subst γ
    apply alternatives k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ (by linarith only [ha'])
    right
    simp only [cycle,freeze] at hd
    unfold ceiling
    field_simp at hd ⊢
    linarith only [hd]
  exact stock_time k m E R f (x 6) γ x hk hm hE hx tx hR hf hf₀ hf₁
    le_rfl hg hg' ha' (.inr hd)

/-- The arguments of the test are fluxes at one equilibrium and sensor
occupations. No comparison of individual rate constants is required. -/
theorem flux_budget (k : Fin 11 → ℝ) (m E R f P γ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hp : k 7 * x 5 + m * (x 2 + x 3 + x 5) ≤ P)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ ∧ γ ≤ 1 / 2)
    (ha : γ * P ≤ k 1 * x 1)
    (hd : γ * P * x 7 ≤ (k 10 * x 7 + (1 + γ) * (k 9 * x 7)) * (x 1 + x 2 + x 5)) :
    Cut.ClassGlobal k m E R := by
  have hg' : 0 ≤ γ := by
    rcases hg with h|h
    · rw [h]; norm_num
    exact (div_pos (add_pos (hx.1 0) (hx.1 7))
      (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))).le.trans h.1
  obtain ⟨hq,ht⟩ := flux_time k m E R P x hk hm hx hp
  apply weighted_turnover k m E R f γ x hk hm hE hx tx hR hf hf₀ hf₁
  · rwa [stock_identity k m E R x hk hm hx]
  · apply le_of_mul_le_mul_right _ (hx.1 1)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq hg').trans ha
  have hP := lt_of_lt_of_le (mul_pos (div_pos (mul_pos (hk 2) (hk 4))
    (add_pos (hk 3) (hk 4))) (hx.1 1)) hq
  have hK := add_nonneg (mul_pos (hk 10) (hx.1 7)).le
    (mul_nonneg (add_nonneg zero_le_one hg') (mul_pos (hk 9) (hx.1 7)).le)
  apply le_of_mul_le_mul_right _ (mul_pos hP (hx.1 7))
  linarith only [hd,mul_le_mul_of_nonneg_left ht hK]


/-- The minimum of the two weights gives a test using only ADP capture,
catalytic removal and the loss budget at the measured pools. -/
theorem capacity (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (h : min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) *
      (k 10 * x 7 + m * (f * R + E)) ≤ min (k 1 * x 1) (k 10 * (x 1 + x 2 + x 5))) :
    Cut.ClassGlobal k m E R := by
  let γ := min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1))
  let P := k 10 * x 7 + m * (f * R + E)
  have hg : 0 ≤ γ := le_min (by norm_num) (div_pos (add_pos (hx.1 0) (hx.1 7))
    (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))).le
  refine flux_budget k m E R f P γ x hk hm hE hx tx hR hf hf₀ hf₁ ?_ ?_ (le_min_iff.mp h).1 ?_
  · have h₆ := hx.2 6
    have h₇ := hx.2 7
    norm_num [envz_field] at h₆ h₇
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
    have he' : x 2 + x 3 + x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 7]
    unfold P
    linarith only [h₆,h₇,congrArg (fun z => m * z) hf,mul_le_mul_of_nonneg_left he' hm]
  · unfold γ
    rcases le_total (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) with h|h
    · exact .inl (min_eq_left h)
    exact .inr ⟨(min_eq_right h).symm.le,min_le_left _ _⟩
  · have hn := mul_nonneg (mul_nonneg (add_nonneg zero_le_one hg)
      (mul_pos (hk 9) (hx.1 7)).le) (add_pos (add_pos (hx.1 1) (hx.1 2)) (hx.1 5)).le
    change γ * P * x 7 ≤ _
    have h₁ : γ * P ≤ k 10 * (x 1 + x 2 + x 5) := (le_min_iff.mp h).2
    linarith only [mul_le_mul_of_nonneg_right h₁ (hx.1 7).le,hn]

/-- The minimum of the two weights gives a test using only ADP capture,
catalytic removal and the loss budget at the measured pools. -/
theorem two_fluxes (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hh : x 7 ≤ x 1 + x 2 + x 5)
    (h : min (1 / 2) ((x 0 + x 7) / (x 0 + x 7 + x 1)) *
      (k 10 * x 7 + m * (f * R + E)) ≤ min (k 1 * x 1) (k 10 * x 7)) :
    Cut.ClassGlobal k m E R := by
  apply capacity k m E R f x hk hm hE hx tx hR hf hf₀ hf₁
  exact h.trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left hh (hk 10).le))

/-- In the ADP-minority case the comparison of sensor occupations becomes
automatic and the two tests involve ratios to the ADP pool. -/
theorem minority (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hxz : x 0 + x 7 ≤ x 1)
    (h : (x 0 + x 7) * (k 10 * x 7 + m * (f * R + E)) ≤
      min (k 1 * x 1) (k 10 * x 7) * (x 0 + x 7 + x 1)) :
    Cut.ClassGlobal k m E R := by
  apply two_fluxes k m E R f x hk hm hE hx tx hR hf hf₀ hf₁
    (by linarith [hx.1 0,hx.1 2,hx.1 5])
  have hz := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  rw [min_eq_right ((div_le_iff₀ hz).mpr (by linarith only [hxz]) :
    (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ 1 / 2),div_mul_eq_mul_div,div_le_iff₀ hz]
  exact h

end LeanTheory.CRN.Design.Critical.Damping
