/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRecycleFamily

/-! # One-sided regulator control from the removal complex -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Only a downward excursion of the removal complex drives the
five rows upwards. Such excursions cannot exceed its steady occupancy. -/
theorem upper_rows (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {a z t v d : ℝ} (hw : Bounds k m a z t v d) (hd₀ : 0 ≤ d)
    {x : State} (hx : x ∈ S) : value k y 4 x ≤ d * y 7 := by
  have hc (i : Row) : Continuous (value k y i) := by
    change Continuous (fun x => value k y i x)
    fin_cases i <;> norm_num [value,changeRows,obs,Filters.read] <;> fun_prop
  choose q hq he using fun i => hS.compact.exists_isMaxOn ⟨x,hx⟩ (hc i).continuousOn
  let M := fun i => value k y i (q i)
  have ho (i : Row) :
      ∃ z ∈ S, ∃ u : Row → ℝ, (∀ j, u j ≤ M j) ∧ -y 7 ≤ u 5 ∧ u i = M i ∧
        drift k m y z u i = 0 := by
    refine ⟨q i,hq i,fun j => value k y j (q i),fun j => he j (hq i),?_,rfl,?_⟩
    · change -y 7 ≤ q i 7 - y 7
      linarith only [hS.nonneg _ (hq i) 7]
    obtain ⟨g,hg,hcl,hd⟩ := hS.lift _ (hq i)
    have hp : IsLocalMax (fun t => value k y i (g t)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change value k y i (g t) ≤ value k y i (g 0)
      rw [hg]
      exact he i (hcl t)
    have hz := hp.hasDerivAt_eq_zero (tangent (k := k) (y := y) i (hd 0))
    rw [hg] at hz
    rw [← coordinates hk hm hy hS _ (hq i)]
    exact hz
  let L := max (max (M 0 - a * y 7) (M 1 - z * y 7))
    (max (M 2 - t * y 7) (max (M 3 - v * y 7) (M 4 - d * y 7)))
  have hL : L ≤ L := le_rfl
  conv_lhs at hL => unfold L
  simp only [max_le_iff] at hL
  obtain ⟨⟨ha,hz⟩,ht,hv,hd⟩ := hL
  have hh := (hy.1 7).le
  have hl : L ≤ 0 := by
    by_contra! hp
    have he := mul_pos hm hp
    have hlt : L < L := by
      change max _ _ < L
      simp only [max_lt_iff]
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
      · obtain ⟨_,_,u,hu,hmin,hi,heq⟩ := ho 0
        norm_num [drift,hi] at heq
        have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
          (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
        have h₁ : u 1 ≤ L + z * y 7 := by linarith only [hz,(hu 1)]
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 0) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.adp hh,
          mul_le_mul_of_nonneg_left h₁ (hk 0).le,
          mul_le_mul_of_nonneg_left hmin (add_pos (hk 10) (mul_pos (hk 0) hα)).le]
      · obtain ⟨_,_,u,hu,hmin,hi,heq⟩ := ho 1
        norm_num [drift,hi] at heq
        have h₀ : u 0 ≤ L + a * y 7 := by linarith only [ha,(hu 0)]
        have h₂ : u 2 ≤ L + t * y 7 := by linarith only [ht,(hu 2)]
        have h₃ : u 3 ≤ L + v * y 7 := by linarith only [hv,(hu 3)]
        have hD := div_pos (mul_pos (hk 2) (hk 3)) (add_pos (hk 3) (hk 4))
        have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (add_pos (hk 1) hD) hq) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.free hh,
          mul_le_mul_of_nonneg_left h₀ (hk 1).le,mul_le_mul_of_nonneg_left h₂ hD.le,
          mul_le_mul_of_nonneg_left h₃ hq.le,mul_le_mul_of_nonneg_left hmin (hk 10).le]
      · obtain ⟨_,_,u,hu,hmin,hi,heq⟩ := ho 2
        norm_num [drift,hi] at heq
        have h₁ : u 1 ≤ L + z * y 7 := by linarith only [hz,(hu 1)]
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos (hk 3) (hk 4)) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.atp hh,
          mul_le_mul_of_nonneg_left h₁ (add_pos (hk 3) (hk 4)).le,
          mul_le_mul_of_nonneg_left hmin (hk 10).le]
      · obtain ⟨_,_,u,hu,hmin,hi,heq⟩ := ho 3
        norm_num [drift,hi] at heq
        have h₄ : u 4 ≤ L + d * y 7 := by linarith only [hd,(hu 4)]
        apply lt_of_mul_lt_mul_left _ (add_pos (hk 7) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.pool hh,
          mul_le_mul_of_nonneg_left h₄ (hk 7).le,mul_le_mul_of_nonneg_left hmin (hk 10).le]
      · by_cases h₄ : 0 ≤ M 4
        swap
        · linarith only [h₄,hp,mul_nonneg hd₀ hh]
        obtain ⟨x,hx,u,hu,hmin,hi,heq⟩ := ho 4
        norm_num [drift,hi] at heq
        have h₂ : u 2 ≤ L + d * y 7 := by
          linarith only [ht,(hu 2),mul_le_mul_of_nonneg_right hw.transfer hh]
        have h₃ : u 3 ≤ L + v * y 7 := by linarith only [hv,(hu 3)]
        have hg := mul_nonneg (hk 5).le (hS.nonneg x hx 4)
        apply lt_of_mul_lt_mul_left _ (add_pos (add_pos_of_nonneg_of_pos hg (hk 6)) hm).le
        linarith only [he,heq,mul_le_mul_of_nonneg_right hw.loss hh,
          mul_le_mul_of_nonneg_left h₂ hg,mul_le_mul_of_nonneg_left h₃ (hk 6).le,
          mul_le_mul_of_nonneg_left hmin (hk 10).le,
          mul_nonneg (mul_pos (hk 5) (hy.1 3)).le h₄]
    exact (lt_irrefl L) hlt
  exact (he 4 hx).trans (sub_nonpos.mp (hd.trans hl))

/-- A lower bound on free regulator, independent of the forward
phosphotransfer association rate. -/
theorem recycle_floor (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {x : State} (hx : x ∈ S) :
    y 4 - x 4 ≤ (recycle k y + k 10) / m * y 7 := by
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hi : y 4 - x 4 = value k y 4 x := by
    norm_num [value,changeRows,obs,Filters.read]
    linarith only [hr,ht]
  rw [hi]
  exact upper_rows hk hm hy hS (recycle_bounds hk hm hy)
    (div_pos (add_pos (recycle_pos hk hy) (hk 10)) hm).le hx

end LeanTheory.CRN.Design.Critical.Driven
