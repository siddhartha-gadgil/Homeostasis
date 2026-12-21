/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenExcessFamily

/-! # ADP release in the driven comparison -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Observed production per sensor outside the two reaction arms. -/
def recycle (k : Fin 11 → ℝ) (y : State) := k 4 * y 2 / (y 0 + y 1 + y 2)

theorem recycle_pos (hk : ∀ i, 0 < k i) (hy : Growth.PositiveSteady k m E R y) :
    0 < recycle k y :=
  div_pos (mul_pos (hk 4) (hy.1 2)) (add_pos (add_pos (hy.1 0) (hy.1 1)) (hy.1 2))

/-- Retain both nucleotide residence times. -/
theorem recycle_bounds (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) :
    let c := (recycle k y + k 10) / m
    let l := recycle k y / (k 3 + k 4)
    let z := c + l
    Bounds k m (z + (k 2 + k 3 + k 4 + m) * l / k 1) z c c c := by
  intro c l z
  have hc : m * c = recycle k y + k 10 := mul_div_cancel₀ _ hm.ne'
  have hd := add_pos (hk 3) (hk 4)
  have hg := recycle_pos hk hy
  have hh : k 2 * k 3 / (k 3 + k 4) + productive k = k 2 := by
    unfold productive
    rw [← add_div,div_eq_iff hd.ne']
    ring
  have ht : (k 3 + k 4) * l = recycle k y := mul_div_cancel₀ _ hd.ne'
  let b := (k 2 + k 3 + k 4 + m) * l / k 1
  have hb : k 1 * b = (k 2 + k 3 + k 4 + m) * l := mul_div_cancel₀ _ (hk 1).ne'
  change Bounds k m (z + b) z c c c
  unfold z
  constructor
  · have h₀ := hy.2 0
    have h₂ := hy.2 2
    have h₇ := hy.2 7
    norm_num [envz_field] at h₀ h₂ h₇
    have hi : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
    let L := y 0 + y 1 + y 2
    have hL : 0 < L := add_pos (add_pos (hy.1 0) (hy.1 1)) (hy.1 2)
    have hl : (k 3 + k 4) * l * L = k 4 * y 2 := by
      rw [ht]; exact div_mul_cancel₀ _ hL.ne'
    have hj : (k 3 + k 4) * productive k = k 2 * k 4 := mul_div_cancel₀ _ hd.ne'
    have hf : k 0 * k 1 * Sensor.ratio k ≤
        (k 0 + m) * k 1 * b + k 1 * (recycle k y + m * l) := by
      apply le_of_mul_le_mul_right _ hL
      apply le_of_mul_le_mul_left _ hd
      have hn : 0 ≤ k 2 * k 4 * m * (y 0 + y 1 + y 2 + y 7) :=
        (mul_pos (mul_pos (mul_pos (hk 2) (hk 4)) hm) (add_pos hL (hy.1 7))).le
      have hj' : (k 3 + k 4) * (k 1 * Sensor.ratio k) = k 2 * k 4 := by rw [supply hk,hj]
      rw [← ht, mul_assoc (k 0), mul_assoc (k 0 + m), hb]
      have he : (k 3 + k 4) * (k 2 + k 3 + k 4 + m) * l * L =
          (k 2 + k 3 + k 4 + m) * (k 4 * y 2) := by
        linarith only [congrArg (fun t => (k 2 + k 3 + k 4 + m) * t) hl]
      rw [show (k 3 + k 4) * (k 0 * (k 1 * Sensor.ratio k) * L) =
        k 0 * ((k 3 + k 4) * (k 1 * Sensor.ratio k)) * L by ring,hj']
      have eq : (k 3 + k 4) * l * L * (k 3 + k 4 + m) = k 4 * k 2 * y 1 := by
        rw [hl]; linarith only [congrArg (fun t => k 4 * t) h₂]
      have e : (k 2 + k 3 + k 4 + m) * (k 4 * y 2) = k 2 * k 4 * (y 1 + y 2) := by
        linarith only [congrArg (fun t => k 4 * t) h₂]
      rw [e] at he
      have aux := congrArg (fun t => (k 0 + m) * t) he
      have aux' := congrArg (fun t => k 1 * t) eq
      unfold L at aux aux' ⊢
      linarith only [aux,aux',congrArg (fun t => k 2 * k 4 * t) hi,hn]
    apply le_of_mul_le_mul_left _ (hk 1)
    linarith only [hf,congrArg (fun t => k 1 * t) hc]
  · linarith only [hb,hc,ht,congrArg (fun t => l * t) hh]
  · linarith only [ht,hc]
  · linarith only [hg,hc]
  · exact le_rfl
  · linarith only [hg,hc]

/-- Use the free OmpR displacement directly. The combined error is one
of the five driven rows. -/
theorem recycle_input (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) :
    ∀ x ∈ S, |x 4 - y 4| ≤ (recycle k y + k 10) / m * M 6 := by
  intro x hx
  obtain ⟨U,hu⟩ := peaks_exist hS ⟨x,hx⟩ y
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hi : x 4 - y 4 = -value k y 4 x := by
    norm_num [value,changeRows,obs,Filters.read]
    linarith only [hr,hr']
  obtain ⟨v,hv,he⟩ := (hu 5).attained
  have h₅ : U 5 ≤ M 6 := he.ge.trans ((h 6).bound v hv)
  rw [hi,abs_neg]
  exact ((hu 4).bound x hx).trans
    ((comparison hk hm hy hS hu (recycle_bounds hk hm hy)).2.2.2.2.trans
      (mul_le_mul_of_nonneg_left h₅ (div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm).le))

/-- Eliminate the free sensor peak through the ATP equation. -/
theorem recycle_split (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i)) {V : ℝ} (hv : 0 ≤ V)
    (hv₀ : ∀ x ∈ S, |x 4 - y 4| ≤ V) :
    let W := E * V / y 4
    M 5 ≤ M 3 + W ∧
    3 * M 3 ≤ 5 * ((y 3 + y 5) / (y 1 + y 2) * (M 0 + M 3) + W) := by
  intro W
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  obtain ⟨hc,hu⟩ := free_input hk hm hy hS h (P := E) (by
    intro x hx
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
    linarith only [he,hS.nonneg x hx 0,hS.nonneg x hx 1,hS.nonneg x hx 2,
      hS.nonneg x hx 5,hS.nonneg x hx 7]) hv₀
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have h₀ : g ≤ k 7 := by
    apply (div_le_iff₀ hL).mpr
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith only [hk 6,hk 7,hm]) (hk 7).le
  have he : 0 < E := by
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hw : 0 ≤ W := div_nonneg (mul_nonneg he.le hv) (hy.1 4).le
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
