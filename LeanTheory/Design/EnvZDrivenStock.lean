/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenGlobal

/-! # Two bounds on the ADP pool independent of transfer rates -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

theorem supply (hk : ∀ i, 0 < k i) : k 1 * Sensor.ratio k = productive k := by
  have hb := hk 1
  have hd := hk 3
  have hf := hk 4
  unfold Sensor.ratio productive
  field_simp

/-- A constant bound except for the potential of the ADP branch. -/
theorem flat (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    let c := (productive k + k 10) / m
    Bounds k m (c + Sensor.ratio k) c c c c := by
  intro c
  have hc : m * c = productive k + k 10 := mul_div_cancel₀ _ hm.ne'
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have ha : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  constructor <;> linarith only [supply hk,hc,hq,mul_pos hm ha]

/-- A displacement of the free sensor is the negative sum of
the displacements in the other three sensor pools. -/
theorem conservation (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) {x} (hx : x ∈ S) :
    obs y 0 x + obs y 1 x + obs y 2 x + obs y 3 x = 0 := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have ht : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  norm_num [obs,Filters.read]
  linarith only [he,ht]

/-- At low productive ATP capture use the two nucleotide balances
directly. The opposing peak appears with coefficient at most one. -/
theorem stock_release (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (h : ∀ i, Peak S (obs y i) (U i)) :
    (k 0 + m) * U 0 - k 0 * U 6 ≤ 2 * k 1 * U 3 := by
  have h₀ : (k 0 + k 1 + m) * U 0 ≤ k 0 * U 6 + k 1 * (U 2 + U 3) := by
    obtain ⟨x,hx,he,hd⟩ := at_peak hS (h 0)
    rw [equation hm hy hS x hx] at hd
    norm_num [rhs] at hd
    have hc := conservation hm hy hS hx
    have hl := congrArg (fun z => k 1 * z) hc
    have hb := mul_le_mul_of_nonneg_left (abs_le.mp ((h 6).bound x hx)).2 (hk 0).le
    rw [← he]
    rcases le_total 0 (obs y 0 x) with hp|hp
    · rw [abs_of_nonneg hp]
      linarith only [hd,hl,hb,mul_le_mul_of_nonneg_left
        (add_le_add (abs_le.mp ((h 2).bound x hx)).1 (abs_le.mp ((h 3).bound x hx)).1) (hk 1).le]
    rw [abs_of_nonpos hp]
    linarith only [hd,hl,mul_le_mul_of_nonneg_left (abs_le.mp ((h 6).bound x hx)).1 (hk 0).le,
      mul_le_mul_of_nonneg_left
        (add_le_add (abs_le.mp ((h 2).bound x hx)).2 (abs_le.mp ((h 3).bound x hx)).2) (hk 1).le]
  have h₂ : U 2 ≤ U 0 + U 3 := by
    obtain ⟨x,hx,he,hd⟩ := at_peak hS (h 2)
    rw [equation hm hy hS x hx] at hd
    norm_num [rhs] at hd
    have hc := conservation hm hy hS hx
    have hl := congrArg (fun z => k 2 * z) hc
    apply le_of_mul_le_mul_left _ (hk 2)
    have hs := mul_nonneg (add_pos (add_pos (hk 3) (hk 4)) hm).le (h 2).pos
    rw [← he] at hs ⊢
    rcases le_total 0 (obs y 2 x) with hp|hp
    · rw [abs_of_nonneg hp] at hs ⊢
      linarith only [hd,hl,hs,mul_le_mul_of_nonneg_left
        (add_le_add (abs_le.mp ((h 0).bound x hx)).1 (abs_le.mp ((h 3).bound x hx)).1) (hk 2).le]
    rw [abs_of_nonpos hp] at hs ⊢
    linarith only [hd,hl,hs,mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.mp ((h 0).bound x hx)).2 (abs_le.mp ((h 3).bound x hx)).2) (hk 2).le]
  linarith only [h₀,mul_le_mul_of_nonneg_left h₂ (hk 1).le]

/-- Discard the additional loss when the ADP excursion exceeds the complex excursion. -/
theorem stock_direct (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {U : Filters.Index → ℝ} (h : ∀ i, Peak S (obs y i) (U i)) :
    m * (U 0 - U 6) ≤ 2 * k 1 * U 3 := by
  rcases le_total (U 0) (U 6) with h'|h'
  · exact (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr h')).trans
      (mul_nonneg (by have := hk 1; positivity) (h 3).pos)
  linarith only [stock_release hk hm hy hS h,mul_le_mul_of_nonneg_left h' (hk 0).le,
    mul_nonneg hm.le (h 6).pos]

/-- Across both ATP regimes the excess ADP displacement has a bound
involving only ADP capture, dilution and catalytic removal. -/
theorem stock_uniform (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i)) :
    m^2 * (U 0 - U 6) ≤ 4 * k 1 * (k 10 + m) * U 6 ∧
    m * (U 4 - U 6) ≤ (productive k + k 10) * U 6 := by
  let c := (productive k + k 10) / m
  have hc : m * c = productive k + k 10 := mul_div_cancel₀ _ hm.ne'
  obtain ⟨ha,hz,ht,hv,_⟩ := comparison hk hm hy hS h (flat hk hm)
  have hh : M 5 = U 6 := by
    have hid (x : State) : value k y 5 x = obs y 6 x := rfl
    obtain ⟨x,hx,he⟩ := (h 5).attained
    obtain ⟨w,hw,he'⟩ := (hu 6).attained
    rw [hid] at he
    apply le_antisymm (he.ge.trans ((hu 6).bound x hx))
    exact he'.ge.trans ((h 5).bound w hw)
  rw [hh] at ha hz ht hv
  change M 2 ≤ c * U 6 at ht
  have h₆ := (hu 6).pos
  have hb := hk 1
  have ho := hk 10
  have h₄ : U 4 ≤ c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    exact he.ge.trans (((h 3).bound x hx).trans hv)
  refine ⟨?_,by
    linarith only [mul_le_mul_of_nonneg_left h₄ hm.le,
      congrArg (fun z => z * U 6) hc,mul_nonneg hm.le h₆]⟩
  rcases le_total (productive k) m with hq|hq
  · have h₃ : U 3 ≤ 2 * c * U 6 := by
      obtain ⟨x,hx,he⟩ := (hu 3).attained
      have h₂ : |obs y 3 x + obs y 4 x| ≤ c * U 6 := ((h 2).bound x hx).trans ht
      have h' := abs_le.mp (((hu 4).bound x hx).trans h₄)
      rw [← he,abs_le]
      constructor <;> linarith only [h'.1,h'.2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
    linarith only [mul_le_mul_of_nonneg_left (stock_direct hk hm hy hS hu) hm.le,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hm hb).le,
      congrArg (fun z => z * k 1 * U 6) hc,mul_le_mul_of_nonneg_right hq (mul_nonneg hb.le h₆)]
  have hα := supply hk
  have h₀ : Sensor.ratio k * (U 0 - U 6) ≤ 2 * c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 0).attained
    have h₁ := abs_le.mp (((h 1).bound x hx).trans hz)
    have h₂ := abs_le.mp (((h 0).bound x hx).trans ha)
    change -((c + Sensor.ratio k) * U 6) ≤ value k y 1 x - Sensor.ratio k * obs y 0 x ∧
      value k y 1 x - Sensor.ratio k * obs y 0 x ≤ (c + Sensor.ratio k) * U 6 at h₂
    change -(c * U 6) ≤ _ ∧ _ ≤ c * U 6 at h₁
    rw [← he]
    rcases le_total 0 (obs y 0 x) with h'|h'
    · rw [abs_of_nonneg h']
      linarith only [h₁.2,h₂.1]
    rw [abs_of_nonpos h']
    linarith only [h₁.1,h₂.2]
  rcases le_total (U 0) (U 6) with h'|h'
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h')).trans
      (by positivity)
  have hq'' : productive k * (m * (U 0 - U 6)) ≤ 2 * k 1 * (productive k + k 10) * U 6 := by
    rw [← hc]
    linarith only [mul_le_mul_of_nonneg_left h₀ (mul_pos hm hb).le,
      congrArg (fun z => z * m * (U 0 - U 6)) hα]
  apply le_of_mul_le_mul_left _ (hm.trans_le hq)
  linarith only [mul_le_mul_of_nonneg_left hq'' hm.le,
    mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_pos hb ho).le h₆),
    mul_nonneg (mul_pos (mul_pos hb hm) (hm.trans_le hq)).le h₆,
    mul_nonneg (mul_pos (mul_pos hb ho) (hm.trans_le hq)).le h₆]

end LeanTheory.CRN.Design.Critical.Driven
