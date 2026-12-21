/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRows

/-! # A linear comparison for the five variables driven by removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- Upper estimates per unit peak deviation of the removal complex.
The transfer row permits any nonnegative transfer association speed. -/
structure Bounds (k : Fin 11 → ℝ) (m a z t v d : ℝ) : Prop where
  adp : k 0 * (z - a) + k 10 + k 0 * Sensor.ratio k ≤ m * a
  free : k 1 * (a - z) + k 2 * k 3 / (k 3 + k 4) * (t - z) +
    productive k * (v - z) + k 10 ≤ m * z
  atp : (k 3 + k 4) * (z - t) + k 10 ≤ m * t
  pool : k 7 * (d - v) + k 10 ≤ m * v
  transfer : t ≤ d
  loss : k 6 * (v - d) + k 10 ≤ m * d

/-- A positive excess over the proposed bounds is impossible because at
the row attaining it the dilution term is strictly inward. -/
theorem comparison (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i))
    {a z t v d : ℝ} (hw : Bounds k m a z t v d) :
    M 0 ≤ a * M 5 ∧ M 1 ≤ z * M 5 ∧ M 2 ≤ t * M 5 ∧
    M 3 ≤ v * M 5 ∧ M 4 ≤ d * M 5 := by
  let L := max (max (M 0 - a * M 5) (M 1 - z * M 5))
    (max (M 2 - t * M 5) (max (M 3 - v * M 5) (M 4 - d * M 5)))
  have hL : L ≤ L := le_rfl
  conv_lhs at hL => unfold L
  simp only [max_le_iff] at hL
  obtain ⟨⟨ha,hz⟩,ht,hv,hd⟩ := hL
  have hh := (h 5).pos
  have ho := oriented_peak hk hm hy hS h
  have hl : L ≤ 0 := by
    by_contra! hp
    have he := mul_pos hm hp
    have hlt : L < L := by
      change max _ _ < L
      simp only [max_lt_iff]
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
      · obtain ⟨_,_,u,hu,hi,heq⟩ := ho 0
        norm_num [drift,hi] at heq
        have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
          (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
        have h₁ : u 1 ≤ L + z * M 5 := by linarith only [hz,(hu 1).2]
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 0) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.adp hh,
          mul_le_mul_of_nonneg_left h₁ (hk 0).le,
          mul_le_mul_of_nonneg_left (hu 5).1 (add_pos (hk 10) (mul_pos (hk 0) hα)).le]
      · obtain ⟨_,_,u,hu,hi,heq⟩ := ho 1
        norm_num [drift,hi] at heq
        have h₀ : u 0 ≤ L + a * M 5 := by linarith only [ha,(hu 0).2]
        have h₂ : u 2 ≤ L + t * M 5 := by linarith only [ht,(hu 2).2]
        have h₃ : u 3 ≤ L + v * M 5 := by linarith only [hv,(hu 3).2]
        have hD := div_pos (mul_pos (hk 2) (hk 3)) (add_pos (hk 3) (hk 4))
        have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (add_pos (hk 1) hD) hq) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.free hh,
          mul_le_mul_of_nonneg_left h₀ (hk 1).le,mul_le_mul_of_nonneg_left h₂ hD.le,
          mul_le_mul_of_nonneg_left h₃ hq.le,mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le]
      · obtain ⟨_,_,u,hu,hi,heq⟩ := ho 2
        norm_num [drift,hi] at heq
        have h₁ : u 1 ≤ L + z * M 5 := by linarith only [hz,(hu 1).2]
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.atp hh,
          mul_le_mul_of_nonneg_left h₁ (add_pos (hk 3) (hk 4)).le,
          mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le]
      · obtain ⟨_,_,u,hu,hi,heq⟩ := ho 3
        norm_num [drift,hi] at heq
        have h₄ : u 4 ≤ L + d * M 5 := by linarith only [hd,(hu 4).2]
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 7) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.pool hh,
          mul_le_mul_of_nonneg_left h₄ (hk 7).le,mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le]
      · obtain ⟨x,hx,u,hu,hi,heq⟩ := ho 4
        norm_num [drift,hi] at heq
        have h₂ : u 2 ≤ L + d * M 5 := by
          linarith only [ht,(hu 2).2,mul_le_mul_of_nonneg_right hw.transfer hh]
        have h₃ : u 3 ≤ L + v * M 5 := by linarith only [hv,(hu 3).2]
        have hg := mul_nonneg (hk 5).le (hS.nonneg x hx 4)
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos_of_nonneg_of_pos hg (hk 6)) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.loss hh,
          mul_le_mul_of_nonneg_left h₂ hg,mul_le_mul_of_nonneg_left h₃ (hk 6).le,
          mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le,
          mul_nonneg (mul_pos (hk 5) (hy.1 3)).le (h 4).pos]
    exact (lt_irrefl L) hlt
  exact ⟨sub_nonpos.mp (ha.trans hl),sub_nonpos.mp (hz.trans hl),
    sub_nonpos.mp (ht.trans hl),sub_nonpos.mp (hv.trans hl),sub_nonpos.mp (hd.trans hl)⟩


/-- The forcing vanishes if the return from these five variables to the
removal complex is strictly weaker than its loss. -/
theorem close (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y)
    {a z t v d : ℝ} (hw : Bounds k m a z t v d)
    (hb : k 8 * (R * max 0 ((z + a) / Sensor.ratio k - 1) + y 0 * (v - 1)) <
      k 9 + k 10 + m) : Global k m E R := by
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw'
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw'⟩ y
  obtain ⟨ha,hz,ht,hv,hd⟩ := comparison hk hm hy hS h hw
  have hh : M 5 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (h 5).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hu,hi,he⟩ := oriented_peak hk hm hy hS h 5
    norm_num [drift,hi] at he
    have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    have hr : x 6 ≤ R := by
      have h₁ : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
      linarith only [h₁,hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
    have hx' : (u 1 - u 0) / Sensor.ratio k - M 5 ≤
        max 0 ((z + a) / Sensor.ratio k - 1) * M 5 := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
      rw [sub_mul,one_mul,div_mul_eq_mul_div]
      apply sub_le_sub _ le_rfl
      apply div_le_div_of_nonneg_right _ hα.le
      linarith only [hz,ha,(hu 1).2,(hu 0).1]
    have hY := mul_le_mul_of_nonneg_left hx' (mul_nonneg (hk 8).le (hS.nonneg x hx 6))
    have hcap := mul_le_mul_of_nonneg_left hr (mul_nonneg (hk 8).le
      (mul_nonneg (le_max_left 0 ((z + a) / Sensor.ratio k - 1)) hp.le))
    linarith only [he,hY,hcap,mul_lt_mul_of_pos_right hb hp,
      mul_le_mul_of_nonneg_left ((hu 3).2.trans hv) (mul_pos (hk 8) (hy.1 0)).le]
  rw [hh,mul_zero] at ha hz ht hv hd
  apply recover hk hm hy hS hw'
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw').trans
  fin_cases i <;> norm_num <;> first | assumption | exact hh.le

end LeanTheory.CRN.Design.Critical.Driven
