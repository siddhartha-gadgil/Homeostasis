/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedRows

/-! # Comparison with filtered removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Driven Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {T : Set Point} {y : State}

theorem filter_le (hk : ∀ i, 0 < k i) (hm : 0 < m) {L : ℝ} (hL : 0 ≤ L) :
    k 10 * L / (k 10 + m) ≤ L := by
  rw [div_le_iff₀ (add_pos (hk 10) hm)]
  linarith only [mul_nonneg hm.le hL]

/-- Compare the first five rows after either shift of the ADP coordinate. -/
theorem compare_rows (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {b : ℝ} {M : Row → ℝ} (h : ∀ i, Peak T (row k b y i) (M i))
    {a d c : ℝ} (ha : 0 ≤ a) (hc : M 5 ≤ c)
    (hc' : productive k * (a + d) ≤ m * c)
    (hf : ∀ g e : ℝ, -M 5 ≤ g → g ≤ M 5 →
      -(k 10 * M 5 / (k 10 + m)) ≤ e → e ≤ k 10 * M 5 / (k 10 + m) →
      k 0 * b * e + (b * k 10 - k 0) * (g - e) ≤ k 0 * a ∧ -b * e ≤ d) :
    M 0 ≤ c + Sensor.ratio k * a ∧ M 1 ≤ c ∧ M 2 ≤ c ∧ M 3 ≤ c ∧ M 4 ≤ c := by
  let L := max (max (M 0 - Sensor.ratio k * a) (M 1)) (max (M 2) (max (M 3) (M 4)))
  have hL : L ≤ L := le_rfl
  conv_lhs at hL => unfold L
  simp only [max_le_iff] at hL
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃,h₄⟩ := hL
  have ho := oriented_row hk hm hy hT h (filter_bound hk hm hT h)
  have hl : L ≤ c := by
    by_contra! hp
    have he := mul_lt_mul_of_pos_left hp hm
    have hlp := mul_pos hm (lt_of_le_of_lt ((h 5).pos.trans hc) hp)
    have hlt : L < L := by
      change max _ _ < L
      simp only [max_lt_iff]
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
      · obtain ⟨_,_,u,e,hu,he₁,he₂,hi,heq⟩ := ho 0
        norm_num [motion,hi] at heq
        have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
          (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
        have hb := hf _ _ (hu 5).1 (hu 5).2 he₁ he₂
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 0) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left hb.1 hα.le,
          mul_le_mul_of_nonneg_left ((hu 1).2.trans h₁) (hk 0).le,
          mul_nonneg (mul_pos hm hα).le ha]
      · obtain ⟨_,_,u,e,hu,he₁,he₂,hi,heq⟩ := ho 1
        norm_num [motion,hi] at heq
        have hb := hf _ _ (hu 5).1 (hu 5).2 he₁ he₂
        have hu₀ : u 0 ≤ L + Sensor.ratio k * a := by linarith only [h₀,(hu 0).2]
        have hD := div_pos (mul_pos (hk 2) (hk 3)) (add_pos (hk 3) (hk 4))
        have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (add_pos (hk 1) hD) hq) hm).le
        linarith only [he,heq,hc',mul_nonneg hm.le (h 5).pos,
          congrArg (fun z => z * a) (Driven.supply hk),mul_le_mul_of_nonneg_left hb.2 hq.le,
          mul_le_mul_of_nonneg_left hu₀ (hk 1).le,
          mul_le_mul_of_nonneg_left ((hu 2).2.trans h₂) hD.le,
          mul_le_mul_of_nonneg_left ((hu 3).2.trans h₃) hq.le]
      · obtain ⟨_,_,u,_,hu,_,_,hi,heq⟩ := ho 2
        norm_num [motion,hi] at heq
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left ((hu 1).2.trans h₁)
          (add_pos (hk 3) (hk 4)).le]
      · obtain ⟨_,_,u,_,hu,_,_,hi,heq⟩ := ho 3
        norm_num [motion,hi] at heq
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 7) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left ((hu 4).2.trans h₄) (hk 7).le]
      · obtain ⟨x,hx,u,e,hu,_,he₂,hi,heq⟩ := ho 4
        norm_num [motion,hi] at heq
        have hg := mul_nonneg (hk 5).le (hT.base.nonneg x hx 4)
        have hj := mul_pos (hk 5) (hy.1 3)
        have heb : e ≤ L := he₂.trans ((filter_le hk hm (h 5).pos).trans (hc.trans hp.le))
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (add_pos_of_nonneg_of_pos hg hj)
          (hk 6)) hm).le
        linarith only [hlp,heq,mul_le_mul_of_nonneg_left heb hj.le,
          mul_le_mul_of_nonneg_left ((hu 2).2.trans h₂) hg,
          mul_le_mul_of_nonneg_left ((hu 3).2.trans h₃) (hk 6).le]
    exact lt_irrefl _ hlt
  exact ⟨by linarith only [hl,h₀],h₁.trans hl,h₂.trans hl,h₃.trans hl,h₄.trans hl⟩


theorem unshifted (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {c : ℝ} (hc : M 5 ≤ c) (hc' : 2 * productive k * M 5 ≤ m * c) :
    M 0 ≤ c + Sensor.ratio k * (2 * M 5) ∧ M 1 ≤ c ∧ M 2 ≤ c ∧ M 3 ≤ c ∧ M 4 ≤ c := by
  apply compare_rows hk hm hy hT h (d := 0) (mul_nonneg (by norm_num) (h 5).pos)
    hc (by linarith only [hc'])
  intro g e hg _ _ he
  constructor
  · have hb := he.trans (filter_le hk hm (h 5).pos)
    linarith only [mul_le_mul_of_nonneg_left hg (hk 0).le,
      mul_le_mul_of_nonneg_left hb (hk 0).le]
  · simp

theorem stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hT : Bundle k m E R y T)
    {M : Row → ℝ} (h : ∀ i, Peak T (row k 0 y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak (Prod.fst '' T) (obs y i) (U i)) :
    m * U 0 ≤ (2 * m + 4 * k 1) * M 5 := by
  have h₅ := (h 5).pos
  rcases le_total (2 * productive k) m with hq|hq
  · obtain ⟨_,_,ht,hv,_⟩ := unshifted hk hm hy hT h le_rfl (mul_le_mul_of_nonneg_right hq h₅)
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
    linarith only [stock_direct hk hm hy hT.base hu,mul_le_mul_of_nonneg_left h₆ hm.le,
      mul_le_mul_of_nonneg_left h₃ (hk 1).le]
  let c := 2 * productive k * M 5 / m
  have hc : m * c = 2 * productive k * M 5 := mul_div_cancel₀ _ hm.ne'
  obtain ⟨ha,hz,_⟩ := unshifted hk hm hy hT h (c := c)
    (by rw [le_div_iff₀ hm]; linarith only [mul_le_mul_of_nonneg_right hq h₅]) hc.ge
  have h₀ : Sensor.ratio k * U 0 ≤ 2 * c + Sensor.ratio k * (2 * M 5) := by
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (hu 0).attained
    have hid : Sensor.ratio k * obs y 0 p.1 = row k 0 y 1 p - row k 0 y 0 p := by
      norm_num [row,weight,value,changeRows]
    have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    rw [← he,← abs_of_pos hα,← abs_mul,hid,abs_of_pos hα]
    exact (abs_sub _ _).trans (by
        linarith only [((h 1).bound p hp).trans hz,
          ((h 0).bound p hp).trans ha])
  apply le_of_mul_le_mul_left _ (show 0 < productive k from
    div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4)))
  have he := mul_le_mul_of_nonneg_left h₀ (mul_pos (hk 1) hm).le
  rw [← Driven.supply hk] at hc ⊢
  linarith only [he,congrArg (fun z => k 1 * z) hc]

end LeanTheory.CRN.Design.Critical.Lifted
