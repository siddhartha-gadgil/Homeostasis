/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTentPotential

/-! # Time comparison for finitely many scalar readings -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Phase Sensor Set Filter
open scoped Topology

private theorem left_max {a b t d : ℝ} {f : ℝ → ℝ} (ha : a < t) (hb : t ≤ b)
    (hd : HasDerivAt f d t) (h : ∀ u ∈ Icc a b, f u ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
    with u hu hu'
  have hu₁ : u < t := hu
  have hu₂ : a < u := hu'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h u ⟨hu₂.le,hu₁.le.trans hb⟩))
    (sub_nonpos.mpr hu₁.le)

/-- A maximum comparison with possibly vanishing component weights. -/
theorem envelope {ι : Type*} [Finite ι] [Nonempty ι] {a b γ U : ℝ}
    (f d : ι → ℝ → ℝ) (w : ι → ℝ) (hab : a ≤ b) (hu : 0 ≤ U)
    (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ i, w i = 0 → ∀ t ∈ Icc a b, f i t = 0)
    (h₀ : ∀ i, f i a ≤ U * w i)
    (hd : ∀ i, ∀ t ∈ Icc a b, HasDerivAt (f i) (d i t) t)
    (h : ∀ t ∈ Icc a b, ∀ D : ℝ, 0 < D → (∀ j, f j t ≤ D * w j) →
      ∀ i, 0 < w i → f i t = D * w i → d i t + γ * f i t < 0) :
    ∀ i, f i b ≤ U * Real.exp (-(γ * (b-a))) * w i := by
  let e := fun t => Real.exp (γ * (t-a))
  have he (t) : 0 < e t := Real.exp_pos _
  let F := fun i t => e t * f i t / w i
  have hF (i) (t) (ht : t ∈ Icc a b) :
      HasDerivAt (F i) (e t * (d i t + γ * f i t) / w i) t := by
    have h₁ := ((((hasDerivAt_id' t).sub_const a).const_mul γ).exp.mul (hd i t ht)).div_const (w i)
    unfold F e
    convert h₁ using 1
    ring
  have aux (i) := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (f := F i) (fun t ht => (hF i t ht).continuousAt.continuousWithinAt)
  choose z hz hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => F i (z i))
  have hle (j) (t) (ht : t ∈ Icc a b) : F j t ≤ F i (z i) := (hmax j ht).trans (hi j)
  have htop : F i (z i) ≤ U := by
    by_contra! hh
    have hp := hu.trans_lt hh
    have hi' : 0 < w i := (hw i).lt_of_ne (by
      intro h'
      simp [F,h'.symm] at hp)
    have ht : a < z i := (hz i).1.lt_of_ne (by
      intro heq
      rw [← heq] at hh
      simp only [F,e,sub_self,mul_zero,Real.exp_zero,one_mul] at hh
      exact (not_lt_of_ge ((div_le_iff₀ hi').mpr (h₀ i))) hh)
    have hder := left_max ht (hz i).2 (hF i _ (hz i)) (hle i)
    let D := F i (z i) / e (z i)
    have hh' (j) : f j (z i) ≤ D * w j := by
      rcases (hw j).eq_or_lt with hj|hj
      · rw [hzero j hj.symm _ (hz i),← hj,mul_zero]
      rw [show D = F i (z i) / e (z i) from rfl,div_mul_eq_mul_div,le_div_iff₀ (he _),mul_comm]
      exact (div_le_iff₀ hj).mp (hle j _ (hz i))
    have hi'' : f i (z i) = D * w i := by
      unfold D F
      have hpos := he (z i)
      field_simp
    have hneg := h _ (hz i) D (div_pos hp (he _)) hh' i hi' hi''
    exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (he _) hneg) hi').not_ge hder
  intro j
  rcases (hw j).eq_or_lt with hj|hj
  · rw [hzero j hj.symm b (right_mem_Icc.mpr hab),← hj,mul_zero]
  have hfin := (div_le_iff₀ hj).mp ((hle j b (right_mem_Icc.mpr hab)).trans htop)
  rw [Real.exp_neg,show Real.exp (γ * (b-a)) = e b from rfl]
  apply le_of_mul_le_mul_left _ (he b)
  convert hfin using 1
  have hp := he b
  field_simp

end LeanTheory.CRN.Design.Critical.Tent
