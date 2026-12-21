/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenAttenuation

/-! # Exact gain for the forced transfer equations -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The two chemical decay rates are real and nonnegative. -/
theorem transfer_roots {b i j : ℝ} (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = b + i + j ∧ α * β = b * j := by
  let s := b + i + j
  let d := Real.sqrt (s^2 - 4*b*j)
  have hd : d^2 = s^2 - 4*b*j := by
    apply Real.sq_sqrt
    unfold s
    nlinarith only [sq_nonneg (b-j),sq_nonneg i,mul_pos hb hi,mul_pos hi hj]
  have hs : 0 < s := add_pos (add_pos hb hi) hj
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  refine ⟨(s+d)/2,(s-d)/2,by positivity,?_,?_,?_⟩
  · nlinarith only [hd,hs,mul_pos hb hj]
  · unfold s
    ring
  nlinarith only [hd]

/-- Separate two first-order filters without enlarging their static gain. -/
theorem cascade_gain (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : ∀ x ∈ S, x 3 ≤ P)
    {V : ℝ} (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let L := k 5 * y 4 + k 6 + k 7 + m
    let g := k 7 * (k 5 * y 4) / L
    let W := P * V / y 4
    (m + g) * M 3 ≤ k 4 * M 2 + g * W := by
  intro L g W
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  obtain ⟨α,β,ha,hb,he,hp'⟩ := transfer_roots ht (hk 6) (hk 7)
  let Z := fun x => α * obs y 3 x - k 7 * obs y 5 x
  obtain ⟨w,hw,hw',hdw⟩ := at_peak hS (h 3)
  have hc : Continuous Z := (continuous_const.mul (Filters.cont y 3)).sub
    (continuous_const.mul (Filters.cont y 5))
  obtain ⟨T,hT⟩ := peak hS.compact ⟨w,hw⟩ hc.continuousOn
  obtain ⟨x,hx,hx'⟩ := hT.attained
  obtain ⟨f,hf,hc',hd⟩ := hS.lift x hx
  have dh := hd 0
  rw [hf] at dh
  have hs := stationary (u := Z) (du := fun v => α * Filters.speed k m E R 3 v -
      k 7 * Filters.speed k m E R 5 v)
    hx (fun v hv => (hT.bound v hv).trans hx'.ge) f hf hc'
    (((Filters.derivative y 3 dh).const_mul α).sub ((Filters.derivative y 5 dh).const_mul (k 7)))
  simp only [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hid : (m + β) * Z x = α * k 4 * obs y 2 x -
      k 7 * k 5 * (x 3 * (x 4 - y 4)) := by
    unfold Z
    have hi := congrArg (fun t => t * (x 3 - y 3 + (x 5 - y 5))) hp'
    have hj := congrArg (fun t => t * k 7 * (x 5 - y 5)) he
    norm_num [obs,Filters.read] at hs ⊢
    linarith only [hi,hj,hs,congrArg (fun t => k 7 * k 5 * y 3 * t) hr,
      congrArg (fun t => k 7 * k 5 * y 3 * t) hr']
  have h₁ := (congrArg abs hid).le.trans (abs_sub _ _)
  have hβ := add_pos_of_pos_of_nonneg hm hb
  rw [abs_mul,abs_of_pos hβ,hx',abs_mul,abs_of_nonneg (mul_nonneg ha (hk 4).le),
    abs_mul (k 7 * k 5),abs_of_pos (mul_pos (hk 7) (hk 5)),abs_mul,
    abs_of_nonneg (hS.nonneg x hx 3)] at h₁
  rw [equation hm hy hS w hw] at hdw
  norm_num [rhs] at hdw
  have hw₀ : (m + α) * obs y 3 w = k 4 * obs y 2 w + Z w := by
    unfold Z
    linarith only [hdw]
  have h₂ := (congrArg abs hw₀).le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg hm ha),hw',abs_mul,abs_of_pos (hk 4)] at h₂
  have h₃ : (m + α) * M 3 ≤ k 4 * M 2 + T :=
    h₂.trans (add_le_add (mul_le_mul_of_nonneg_left ((h 2).bound w hw) (hk 4).le) (hT.bound w hw))
  have h₄ : (m + β) * T ≤ α * k 4 * M 2 + k 7 * k 5 * (P * V) :=
    h₁.trans (add_le_add (mul_le_mul_of_nonneg_left ((h 2).bound x hx) (mul_nonneg ha (hk 4).le))
      (mul_le_mul_of_nonneg_left (mul_le_mul (hp x hx) (hv₀ x hx) (abs_nonneg _)
        ((hS.nonneg x hx 3).trans (hp x hx))) (mul_pos (hk 7) (hk 5)).le))
  have hi : L * (m + g) = (m + β) * (m + α) := by
    rw [mul_add,show L * g = _ from mul_div_cancel₀ (k 7 * (k 5 * y 4)) hL.ne']
    unfold L
    linarith only [hp',congrArg (fun t => m * t) he]
  have hj : L * (g * W) = k 7 * k 5 * (P * V) := by
    have := hy.1 4
    unfold g W
    field_simp
  apply le_of_mul_le_mul_left _ hL
  rw [← mul_assoc,hi,mul_add L,hj,show L = m + β + α by unfold L; linarith only [he]]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hβ.le]

/-- Eliminate the free sensor peak through the ATP equation. -/
theorem cascade_split (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {P : ℝ} (hp : 0 ≤ P)
    (hP : ∀ x ∈ S, x 3 ≤ P) {V : ℝ} (hv : 0 ≤ V)
    (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let W := P * V / y 4
    M 5 ≤ M 3 + W ∧
    M 3 ≤ ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3) + W) := by
  intro W
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  have hc := (free_input hk hm hy hS h hP hv₀).1
  have hu := cascade_gain hk hm hy hS h hP hv₀
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have h₀ : g ≤ k 7 := by
    apply (div_le_iff₀ hL).mpr
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith only [hk 6,hk 7,hm]) (hk 7).le
  have hw : 0 ≤ W := div_nonneg (mul_nonneg hp hv) (hy.1 4).le
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  norm_num [envz_field] at h₂ h₃ h₅
  have ha := nucleotide_atp hk hm hy hS h
  have hi : g * (y 3 + y 5) = k 7 * y 5 := by
    rw [show g = _ from (rfl : g = k 7 * (k 5 * y 4) / L),div_mul_eq_mul_div,
      div_eq_iff hL.ne']
    unfold L
    linarith only [congrArg (fun t => k 7 * t) h₅]
  have hj : (m + g) * (y 3 + y 5) = k 4 * y 2 := by linarith only [hi,h₃,h₅]
  refine ⟨le_of_mul_le_mul_left (hc.trans (mul_le_mul_of_nonneg_right h₀
    (add_nonneg (h 3).pos hw))) (hk 7),?_⟩
  have hb : k 4 * M 2 ≤ (m + g) * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3)) := by
    rw [← mul_assoc,← mul_div_assoc,hj,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (hk 4).le
  apply le_of_mul_le_mul_left _ (add_pos hm hg)
  linarith only [hu,hb,mul_nonneg hm.le hw]

end LeanTheory.CRN.Design.Critical.Driven
