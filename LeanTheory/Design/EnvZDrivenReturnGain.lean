/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenDonorExitGlobal

/-! # Stock control from the ATP branch of the donor cycle -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}




/-- Resolve ATP capture and conversion as a pair of real filters,
with transfer acting as an external input. -/
theorem return_gain (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) :
    (m + cycleRate k m) * M 3 ≤ k 7 * M 5 + cycleRate k m * M 0 := by
  let K := k 2 + k 3 + k 4 + m
  have hK : 0 < K := add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm
  obtain ⟨α,β,ha,hb,he,hp⟩ := transfer_roots (hk 2) (hk 3) (hk 4)
  let Z := fun x => α * obs y 3 x + k 4 * obs y 2 x
  obtain ⟨w,hw,hw',hdw⟩ := at_peak hS (h 3)
  have hc : Continuous Z := (continuous_const.mul (Filters.cont y 3)).add
    (continuous_const.mul (Filters.cont y 2))
  obtain ⟨T,hT⟩ := peak hS.compact ⟨w,hw⟩ hc.continuousOn
  obtain ⟨x,hx,hx'⟩ := hT.attained
  obtain ⟨f,hf,hc',hd⟩ := hS.lift x hx
  have dh := hd 0
  rw [hf] at dh
  have hs := stationary (u := Z) (du := fun v => α * Filters.speed k m E R 3 v +
      k 4 * Filters.speed k m E R 2 v)
    hx (fun v hv => (hT.bound v hv).trans hx'.ge) f hf hc'
    (((Filters.derivative y 3 dh).const_mul α).add ((Filters.derivative y 2 dh).const_mul (k 4)))
  simp only [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hid : (m + β) * Z x = -(α * k 7 * obs y 5 x) -
      k 4 * k 2 * obs y 0 x := by
    unfold Z
    linarith only [hs,congrArg (fun t => k 4 * obs y 2 x * t) he,
      congrArg (fun t => obs y 3 x * t) hp,
      congrArg (fun t => k 4 * k 2 * t) (conservation hm hy hS hx)]
  have h₁ := (congrArg abs hid).le.trans (abs_sub _ _)
  have hβ := add_pos_of_pos_of_nonneg hm hb
  rw [abs_mul,abs_of_pos hβ,hx',abs_neg,abs_mul,abs_of_nonneg (mul_nonneg ha (hk 7).le),
    abs_mul (k 4 * k 2),abs_of_pos (mul_pos (hk 4) (hk 2))] at h₁
  rw [equation hm hy hS w hw] at hdw
  norm_num [rhs] at hdw
  have hw₀ : (m + α) * obs y 3 w = Z w - k 7 * obs y 5 w := by
    unfold Z
    linarith only [hdw]
  have h₂ := (congrArg abs hw₀).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg hm ha),hw',abs_mul,abs_of_pos (hk 7)] at h₂
  have h₃ : (m + α) * M 3 ≤ T + k 7 * M 5 :=
    h₂.trans (add_le_add (hT.bound w hw) (mul_le_mul_of_nonneg_left ((h 5).bound w hw) (hk 7).le))
  have h₄ : (m + β) * T ≤ α * k 7 * M 5 + k 4 * k 2 * M 0 :=
    h₁.trans (add_le_add (mul_le_mul_of_nonneg_left ((h 5).bound x hx) (mul_nonneg ha (hk 7).le))
      (mul_le_mul_of_nonneg_left ((h 0).bound x hx) (mul_pos (hk 4) (hk 2)).le))
  have hf : K * cycleRate k m = k 2 * k 4 := by
    unfold cycleRate K
    rw [mul_div_cancel₀ _ hK.ne']
  have hi : K * (m + cycleRate k m) = (m + β) * (m + α) := by
    rw [mul_add,hf]
    unfold K
    linarith only [hp,congrArg (fun t => m * t) he]
  apply le_of_mul_le_mul_left _ hK
  rw [← mul_assoc,hi,mul_add K,← mul_assoc K (cycleRate k m),hf,
    show K = m + β + α by unfold K; linarith only [he]]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hβ.le]


/-- The supply rate cancels from the stock comparison. -/
theorem return_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) (ha : k 0 ≤ k 3 + k 4) :
    loadRatio k m * (k 0 + m) * (M 0 - M 6) ≤ k 7 * M 5 := by
  have hs := nucleotide_full hk hm hy hS h ha
  have h₂ := hy.2 2
  norm_num [envz_field] at h₂
  have h₀ := (load_eq hk hm hy).2.1
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hn := (load_eq hk hm hy).1
  have hi : loadRatio k m * (k 1 * y 1) = cycleRate k m * (y 1 + y 2) := by
    rw [cycle_balance hk hm hy,← mul_assoc,h₀]
    apply le_antisymm
    all_goals
      apply le_of_mul_le_mul_right _ hd
      field_simp
      linarith only [congrArg (fun t => k 4 * t) h₂]
  have hu : loadRatio k m * (k 0 + m) * (M 0 - M 6) ≤ cycleRate k m * (M 3 - M 0) := by
    apply le_of_mul_le_mul_left _ (add_pos (hy.1 1) (hy.1 2))
    linarith only [mul_le_mul_of_nonneg_left hs hn.le,congrArg (fun t => t * (M 3 - M 0)) hi,
      mul_nonneg (mul_pos (mul_pos hn hm) (add_pos (hy.1 1) (hy.1 2))).le (h 6).pos]
  linarith only [hu,return_gain hk hm hy hS h,mul_nonneg hm.le (h 3).pos]

/-- Choose the complex coefficient to cancel either the complex term
or the donor term in the compensated equation. -/
theorem return_weight {A m b J K g : ℝ}
    (ha : 0 < A) (hm : 0 < m) (hb : 0 < b) (hj : 0 < J) (hk : 0 < K)
    (he : g * K = J * b) (hq : 4 * g ≤ K)
    (hg : 0.4 * A ≤ g) (hg' : g ≤ A) :
    ∃ p : ℝ, 0 < p ∧ p * b ≤ A ∧ 0 ≤ J - p * (K - (A + m)) ∧
      3 * (J - p * (K - (A + m))) * b ≤ (p * b + 2 * m) * K := by
  rcases le_total (J*b) (A*(K-(A+m))) with hh|hh
  · have h : 0 < K-(A+m) := pos_of_mul_pos_right ((mul_pos hj hb).trans_le hh) ha.le
    refine ⟨J/(K-(A+m)),div_pos hj h,?_,?_,?_⟩
    · rw [div_mul_eq_mul_div,div_le_iff₀ h]
      exact hh
    · rw [div_mul_cancel₀ _ h.ne',sub_self]
    rw [div_mul_cancel₀ _ h.ne',sub_self,mul_zero,zero_mul]
    positivity
  refine ⟨A/b,div_pos ha hb,(div_mul_cancel₀ _ hb.ne').le,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hb
    linarith only [hh,congrArg (fun t => t*(K-(A+m))) (div_mul_cancel₀ A hb.ne')]
  have hp : 3 * A * (A+m) ≤ (4*A - 3*g + 2*m) * K := by
    have ht : 0 ≤ 4*A - 3*g + 2*m := by linarith only [ha,hg',hm]
    apply le_trans _ (mul_le_mul_of_nonneg_left hq ht)
    linarith only [mul_nonneg (sub_nonneg.mpr hg') (show 0 ≤ g-0.4*A by linarith only [hg]),
      mul_le_mul_of_nonneg_left hg' ha.le,mul_le_mul_of_nonneg_left hg hm.le,sq_nonneg A,
      mul_pos ha hm]
  linarith only [hp,he,congrArg (fun t => t*(K-(A+m))) (div_mul_cancel₀ A hb.ne'),
    congrArg (fun t => t*K) (div_mul_cancel₀ A hb.ne')]

end LeanTheory.CRN.Design.Critical.Driven
