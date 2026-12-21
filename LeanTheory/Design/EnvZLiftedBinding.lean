/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedDelivery

/-! # Global stability independently of ADP binding -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem small_pool_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i))
    (ht : M 2 ≤ M 5) (hv : M 3 ≤ M 5) :
    U 0 ≤ 6 * M 5 := by
  have h₅ := (h 5).pos
  have h₃ : U 3 ≤ 2 * M 5 := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 3).attained
    have hid : obs y 3 p.1 = row k 0 y 2 p - row k 0 y 3 p := by
      norm_num [row,weight,value,changeRows]
    rw [← he,hid]
    exact (abs_sub _ _).trans (by
      linarith only [((h 2).bound p hp).trans ht,
        ((h 3).bound p hp).trans hv])
  have h₆ : U 6 ≤ 2 * M 5 := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 6).attained
    have hid : obs y 6 p.1 = row k 0 y 5 p - p.2 := by
      norm_num [row,weight,value,changeRows]
    rw [← he,hid]
    exact (abs_sub _ _).trans (by
      linarith only [(h 5).bound p hp,
        (filter_bound hk hm hT h p hp).trans (filter_le hk hm h₅)])
  linarith only [nucleotide_stock hk hm hy hT.base hu,h₆,h₃]

theorem release_cases (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i)) :
    (U 0 ≤ 6 * M 5 ∧ M 3 ≤ M 5) ∨
      (m * U 0 ≤ 4 * k 0 * M 5 ∧ m < 2 * k 0 * Sensor.ratio k) := by
  by_cases hq : 2 * k 0 * Sensor.ratio k ≤ m
  · obtain ⟨_,_,ht,hv,_⟩ :=
      release_flat hk hm hy hT h le_rfl (mul_le_mul_of_nonneg_right hq (h 5).pos)
    exact Or.inl ⟨small_pool_stock hk hm hy hT h hu ht hv,hv⟩
  refine Or.inr ⟨?_,lt_of_not_ge hq⟩
  let c := 2 * k 0 * Sensor.ratio k * M 5 / m
  have hc : m * c = 2 * k 0 * Sensor.ratio k * M 5 := mul_div_cancel₀ _ hm.ne'
  have hc' : M 5 ≤ c := by
    apply le_of_mul_le_mul_left _ hm
    rw [hc]
    exact mul_le_mul_of_nonneg_right (lt_of_not_ge hq).le (h 5).pos
  obtain ⟨ha,hz,_⟩ := release_flat hk hm hy hT h hc' hc.ge
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have h₀ : Sensor.ratio k * U 0 ≤ c + c := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 0).attained
    have hid : Sensor.ratio k * obs y 0 p.1 = row k 0 y 1 p - row k 0 y 0 p := by
      norm_num [row,weight,value,changeRows]
    rw [← he,← abs_of_pos hα,← abs_mul,hid]
    exact (abs_sub _ _).trans
      (add_le_add (((h 1).bound p hp).trans hz) (((h 0).bound p hp).trans ha))
  apply le_of_mul_le_mul_left _ hα
  linarith only [hc,mul_le_mul_of_nonneg_left h₀ hm.le]

/-- Only ADP release and regulator association occur in the kinetic
test. A slow effective phosphorylation step removes the release test. -/
theorem binding_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hs : 6 * k 8 * R ≤ m)
    (ha : (4 * k 0 + 2 * m) * k 8 * R ≤ m ^ 2 ∨ 2 * k 0 * Sensor.ratio k ≤ m) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨T,hT,hw'⟩ := bundle_exists hm y hS hw
  obtain ⟨p,hp,rfl⟩ := hw'
  have hx : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
  obtain ⟨M,h⟩ := row_peaks hT ⟨p,hp⟩ 0
  obtain ⟨U,hu⟩ := peaks hT.base ⟨_,hx⟩ y
  have hz : M 5 = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (h 5).pos (Ne.symm hn)
    have hx' := return_peak hk hm hy hT h hu
    have hl : k 10 * M 5 / (k 10 + m) < M 5 := by
      rw [div_lt_iff₀ (add_pos (hk 10) hm)]
      linarith only [mul_pos hm hpos]
    have he : m * M 5 < k 8 * R * U 0 + k 8 * y 0 * (M 3 - M 5) :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (hk 9) (sub_pos.mpr hl))) hx'
    rcases release_cases hk hm hy hT h hu with ⟨h₀,hv⟩|⟨h₀,hq⟩
    · linarith only [he,mul_le_mul_of_nonneg_left h₀ (mul_pos (hk 8) hR).le,
        mul_le_mul_of_nonneg_left hv (mul_pos (hk 8) (hy.1 0)).le,
        mul_le_mul_of_nonneg_right hs hpos.le]
    have hb := ha.resolve_right (not_le.mpr hq)
    have hv := weighted_pool hk hm hy hT h (by linarith only [hs,hm]) hR
    linarith only [mul_lt_mul_of_pos_left he hm,
      mul_le_mul_of_nonneg_left h₀ (mul_pos (hk 8) hR).le,
      mul_le_mul_of_nonneg_left hv (mul_pos hm (hk 8)).le,
      mul_le_mul_of_nonneg_right hb hpos.le]
  obtain ⟨ha,hz',ht,hv,hd⟩ := unshifted hk hm hy hT h hz.le (by simp [hz])
  simp only [hz,mul_zero,add_zero] at ha
  have he := filter_bound hk hm hT h p hp
  simp only [hz,mul_zero,zero_div,abs_nonpos_iff] at he
  apply Driven.recover hk hm hy hT.base hx
  intro i
  have hb := (h i).bound p hp
  simp only [row,he,mul_zero,add_zero] at hb
  apply abs_nonpos_iff.mp
  apply hb.trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

/-- Slow release permits every positive rate of ADP binding. -/
theorem slow_off_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hs : 6 * k 8 * R ≤ m) (ha : k 0 ≤ m) :
    ∀ E, 0 < E → Global k m E R := by
  apply binding_global hk hm hR hs
  left
  linarith only [mul_le_mul_of_nonneg_left hs hm.le,
    mul_le_mul_of_nonneg_right ha (mul_pos (hk 8) hR).le]

/-- Slow passage from the ADP pool to phosphorylation also suffices,
with no independent rate bound on either nucleotide reaction. -/
theorem slow_path_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hs : 6 * k 8 * R ≤ m) (ha : 2 * k 0 * k 2 * k 4 ≤ m * k 1 * (k 3 + k 4)) :
    ∀ E, 0 < E → Global k m E R := by
  apply binding_global hk hm hR hs
  right
  unfold Sensor.ratio
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
  linarith only [ha]

end LeanTheory.CRN.Design.Critical.Lifted
