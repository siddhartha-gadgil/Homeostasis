/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedGlobal

/-! # Controlling the ADP pool through filtered ADP release -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem scaled_filter (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hT : Bundle k m E R y T) {M : Row → ℝ}
    (h : ∀ i, Peak T (row k (k 0 / k 10) y i) (M i)) (p : Point) (hp : p ∈ T) :
    |k 0 / k 10 * p.2| ≤ k 0 / (k 10 + m) * M 5 := by
  have ht := hk 10
  have hs := add_pos ht hm
  have hb := div_pos (hk 0) ht
  rw [abs_mul,abs_of_pos hb]
  apply (mul_le_mul_of_nonneg_left (filter_bound hk hm hT h p hp) hb.le).trans_eq
  field_simp

/-- Retain dilution in the first shifted row. -/
theorem release_rows (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k (k 0 / k 10) y i) (M i))
    {a c : ℝ} (ha : a = k 0 / (k 10 + m) * M 5) (hc : M 5 ≤ c)
    (hc' : 2 * productive k * a ≤ m * c) :
    (k 0 + m) * M 0 ≤ k 0 * (c + Sensor.ratio k * a) ∧
    M 1 ≤ c ∧ M 2 ≤ c ∧ M 3 ≤ c := by
  have hp := div_pos (hk 0) (hk 10)
  have ha' : 0 ≤ a := ha.symm ▸ mul_nonneg (div_pos (hk 0) (add_pos (hk 10) hm)).le (h 5).pos
  have hid : k 0 / k 10 * (k 10 * M 5 / (k 10 + m)) = a := by
    rw [ha]
    have ht := hk 10
    have hs := add_pos ht hm
    field_simp
  have hb := compare_rows hk hm hy hT h ha' hc (d := a) (by linarith only [hc'])
  have hh : M 0 ≤ c + Sensor.ratio k * a ∧ M 1 ≤ c ∧ M 2 ≤ c ∧ M 3 ≤ c ∧ M 4 ≤ c := by
    apply hb
    intro g e _ _ he₁ he₂
    rw [div_mul_cancel₀ _ (hk 10).ne',sub_self,zero_mul,add_zero,mul_assoc]
    constructor
    · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he₂ hp.le).trans_eq hid)
        (hk 0).le
    linarith only [hid,mul_le_mul_of_nonneg_left he₁ hp.le]
  obtain ⟨_,hz,ht,hv,_⟩ := hh
  refine ⟨?_,hz,ht,hv⟩
  obtain ⟨_,_,u,e,hu,_,he₂,hi,he⟩ :=
    oriented_row hk hm hy hT h (filter_bound hk hm hT h) 0
  norm_num [motion,hi,div_mul_cancel₀ _ (hk 10).ne'] at he
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  linarith only [he,mul_le_mul_of_nonneg_left ((hu 1).2.trans hz) (hk 0).le,
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he₂ hp.le).trans_eq hid)
      (mul_pos (hk 0) hα).le]

/-- Subtract the accumulated release before taking the stock maximum. -/
theorem release_direct (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k (k 0 / k 10) y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i))
    {a : ℝ} (ha : a = k 0 / (k 10 + m) * M 5) :
    (k 0 + m) * U 0 ≤ (2 * k 0 + m + 2 * k 1) * a + 2 * k 1 * U 3 := by
  let f : Point → ℝ := fun p => obs y 0 p.1 - k 0 / k 10 * p.2
  have hf : Continuous f := ((Filters.cont y 0).comp continuous_fst).sub
    (continuous_const.mul continuous_snd)
  obtain ⟨w,hw,_⟩ := (h 5).attained
  obtain ⟨L,hL⟩ := peak hT.compact ⟨w,hw⟩ hf.continuousOn
  have hx : U 0 ≤ L + a := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 0).attained
    rw [← he,← sub_add_cancel (obs y 0 p.1) (k 0 / k 10 * p.2),ha]
    exact (abs_add_le _ _).trans (add_le_add (hL.bound p hp) (scaled_filter hk hm hT h p hp))
  have hl : (k 0 + k 1 + m) * L ≤ (k 0 + k 1) * a + k 1 * (U 2 + U 3) := by
    obtain ⟨p,hp,he⟩ := hL.attained
    obtain ⟨g,hg,hc,hd⟩ := hT.lift p hp
    have hd' := hd 0
    rw [hg] at hd'
    have ds : HasDerivAt (fun t => (g t).2) (field k m E R y p).2 0 := hd'.snd
    have hz := stationary (u := f) (du := fun z => Filters.speed k m E R 0 z.1 -
      k 0 / k 10 * (field k m E R y z).2)
      hp (fun z hz => (hL.bound z hz).trans he.ge) g hg hc
      ((Filters.derivative y 0 hd'.fst).sub (ds.const_mul (k 0 / k 10)))
    have hp' : p.1 ∈ Prod.fst '' T := ⟨_,hp,rfl⟩
    rw [equation hm hy hT.base p.1 hp'] at hz
    change rhs k m y p.1 (fun j => obs y j p.1) 0 -
      k 0 / k 10 * (k 10 * obs y 6 p.1 - m * p.2) = 0 at hz
    norm_num [rhs] at hz
    have heq : (k 0 + k 1 + m) * f p =
        -(k 0 + k 1) * (k 0 / k 10 * p.2) - k 1 * (obs y 2 p.1 + obs y 3 p.1) := by
      unfold f
      linarith only [hz,congrArg (fun z => k 1 * z) (Driven.conservation hm hy hT.base hp'),
        congrArg (fun z => z * obs y 6 p.1) (div_mul_cancel₀ (k 0) (hk 10).ne')]
    rw [← he,← abs_of_pos (add_pos (add_pos (hk 0) (hk 1)) hm),← abs_mul,heq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_of_pos (add_pos (hk 0) (hk 1)),abs_mul (k 1),abs_of_pos (hk 1),ha]
    exact add_le_add (mul_le_mul_of_nonneg_left (scaled_filter hk hm hT h p hp)
      (add_pos (hk 0) (hk 1)).le) (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add ((hu 2).bound _ hp') ((hu 3).bound _ hp'))) (hk 1).le)
  have hu₂ : U 2 ≤ U 0 + U 3 := by
    obtain ⟨x,hx,he,hd⟩ := at_peak hT.base (hu 2)
    rw [equation hm hy hT.base x hx] at hd
    norm_num [rhs] at hd
    have hc := Driven.conservation hm hy hT.base hx
    have hl := congrArg (fun z => k 2 * z) hc
    apply le_of_mul_le_mul_left _ (hk 2)
    have hs := mul_nonneg (add_pos (add_pos (hk 3) (hk 4)) hm).le (hu 2).pos
    rw [← he] at hs ⊢
    rcases le_total 0 (obs y 2 x) with hp|hp
    · rw [abs_of_nonneg hp] at hs ⊢
      linarith only [hd,hl,hs,mul_le_mul_of_nonneg_left
        (add_le_add (abs_le.mp ((hu 0).bound x hx)).1 (abs_le.mp ((hu 3).bound x hx)).1) (hk 2).le]
    rw [abs_of_nonpos hp] at hs ⊢
    linarith only [hd,hl,hs,mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.mp ((hu 0).bound x hx)).2 (abs_le.mp ((hu 3).bound x hx)).2) (hk 2).le]
  linarith only [hl,mul_le_mul_of_nonneg_left hx (add_pos (add_pos (hk 0) (hk 1)) hm).le,
    mul_le_mul_of_nonneg_left hu₂ (hk 1).le]

theorem release_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k (k 0 / k 10) y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i))
    (hs : k 0 ≤ k 10 + m) :
    (k 0 + m) * m * U 0 ≤ m * (2 * k 0 + m) * (k 0 / (k 10 + m) * M 5) +
      4 * k 1 * (k 0 + m) * M 5 := by
  let a := k 0 / (k 10 + m) * M 5
  have had : (k 10 + m) * a = k 0 * M 5 := by
    unfold a
    rw [← mul_assoc,mul_div_cancel₀ _ (add_pos (hk 10) hm).ne']
  have ha := mul_nonneg (div_pos (hk 0) (add_pos (hk 10) hm)).le (h 5).pos
  have ha' : a ≤ M 5 := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 10) hm)
    rw [had]
    exact mul_le_mul_of_nonneg_right hs (h 5).pos
  rcases le_total (2 * productive k * a) (m * M 5) with hq|hq
  · obtain ⟨_,_,ht,hv⟩ := release_rows hk hm hy hT h (a := a) rfl le_rfl hq
    have h₃ : U 3 ≤ 2 * M 5 := by
      obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 3).attained
      have hid : obs y 3 p.1 = row k (k 0 / k 10) y 2 p - row k (k 0 / k 10) y 3 p := by
        norm_num [row,weight,value,changeRows]
      rw [← he,hid]
      exact (abs_sub _ _).trans (by
        linarith only [((h 2).bound p hp).trans ht,((h 3).bound p hp).trans hv])
    have h₀ := release_direct hk hm hy hT h hu (a := a) rfl
    linarith only [mul_le_mul_of_nonneg_left h₀ hm.le,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hm (hk 1)).le,
      congrArg (fun z => k 1 * z) had,mul_nonneg (mul_pos (hk 1) (hk 10)).le ha,
      mul_nonneg (mul_pos (hk 1) (hk 0)).le (h 5).pos]
  let c := 2 * productive k * a / m
  have hc : m * c = 2 * productive k * a := mul_div_cancel₀ _ hm.ne'
  have hc' : M 5 ≤ c := by
    apply le_of_mul_le_mul_left _ hm
    exact hq.trans_eq hc.symm
  obtain ⟨hu₀,hz,_⟩ := release_rows hk hm hy hT h (a := a) rfl hc' hc.ge
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have h₀ : Sensor.ratio k * U 0 ≤ c + M 0 + Sensor.ratio k * a := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 0).attained
    have hid : Sensor.ratio k * obs y 0 p.1 = row k (k 0 / k 10) y 1 p -
        row k (k 0 / k 10) y 0 p + Sensor.ratio k * (k 0 / k 10 * p.2) := by
      norm_num [row,weight,value,changeRows]
      ring
    rw [← he,← abs_of_pos hα,← abs_mul,hid,abs_of_pos hα]
    apply (abs_add_le _ _).trans
    rw [abs_mul (Sensor.ratio k),abs_of_pos hα]
    exact add_le_add ((abs_sub _ _).trans
      (add_le_add (((h 1).bound p hp).trans hz) ((h 0).bound p hp)))
      (mul_le_mul_of_nonneg_left (scaled_filter hk hm hT h p hp) hα.le)
  have he : (k 0 + m) * (Sensor.ratio k * U 0) ≤
      (2 * k 0 + m) * (Sensor.ratio k * a) + 2 * (k 0 + m) * c := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (add_pos (hk 0) hm).le,hu₀,hc,
      mul_nonneg hm.le ((h 5).pos.trans hc')]
  apply le_of_mul_le_mul_left _ hα
  rw [← Driven.supply hk] at hc
  linarith only [mul_le_mul_of_nonneg_left he hm.le,
    congrArg (fun z => (k 0 + m) * z) hc,
    mul_le_mul_of_nonneg_left ha' (mul_pos (mul_pos (hk 1) hα) (add_pos (hk 0) hm)).le]

end LeanTheory.CRN.Design.Critical.Lifted
