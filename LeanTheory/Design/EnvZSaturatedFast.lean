/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSaturatedGlobal

/-! # Fast phosphate delivery can compensate for catalytic removal -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- Rate comparisons without a sensor abundance or an upper bound
on the removal rate in units of dilution. -/
structure Fast (k : Fin 11 → ℝ) (m R : ℝ) : Prop where
  delivery : 2 * k 10 ≤ 2 * m + k 7
  binding : 2 * k 10 + k 6 ≤ m + k 5 * R
  release : k 6 ≤ 2 * delivered k m
  supply : k 10 ≤ delivered k m

/-- A half unit of extra allowance on the total phosphorylated pool
can absorb the catalytic input in the presence of rapid delivery. -/
theorem free_budget (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hf : Fast k m R) {p r : ℝ} (hp : 0 < p) (hr₀ : 0 ≤ r) (hr₁ : r ≤ R) :
    let t := (delivered k m + k 10) / m
    let d := 1 / 2 + t * R / (R + p)
    k 5 * r * (t - d) - k 5 * p * d + k 6 * (1 / 2) + k 10 ≤ m * d := by
  intro t d
  have ht : m * t = delivered k m + k 10 := mul_div_cancel₀ _ hm.ne'
  have ht' : 0 < t := div_pos (add_pos ((hk 10).trans_le hf.supply) (hk 10)) hm
  have hd : 1 / 2 ≤ d := le_add_of_nonneg_right (div_pos (mul_pos ht' hr) (add_pos hr hp)).le
  rcases le_total t d with h|h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le hr₀) (sub_nonpos.mpr h),
      mul_nonneg (mul_pos (hk 5) hp).le ((by norm_num : (0:ℝ) ≤ 1/2).trans hd),
      mul_le_mul_of_nonneg_left h hm.le,hf.release,ht]
  have he : (d - 1/2) * (R + p) = t * R := by
    unfold d
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (add_pos hr hp).ne']
  linarith only [mul_le_mul_of_nonneg_right hr₁ (mul_nonneg (hk 5).le (sub_nonneg.mpr h)),
    congrArg (fun z => k 5 * z) he,mul_le_mul_of_nonneg_left hd hm.le,
    mul_pos (hk 5) hp,hf.binding]

/-- The comparison uses different allowances on free unphosphorylated
regulator and total phosphorylated regulator. -/
theorem fast_peak (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i))
    (hf : Fast k m R) :
    M 3 ≤ (1 + (delivered k m + k 10) / m * R / (R + y 3)) * M 5 := by
  let t := (delivered k m + k 10) / m
  let d := 1 / 2 + t * R / (R + y 3)
  let v := 1 + t * R / (R + y 3)
  have hdiff : v = d + 1 / 2 := by unfold d v; ring
  have ht : M 2 ≤ t * M 5 := by
    unfold t
    rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm (M 2)]
    exact atp_peak hk hm hy hS h
  have hv : k 7 * (d - v) + k 10 ≤ m * v := by
    have hq := (hk 10).trans_le hf.supply
    have h₀ : 1 ≤ v := le_add_of_nonneg_right
      (div_pos (mul_pos (div_pos (add_pos hq (hk 10)) hm) hr) (add_pos hr (hy.1 3))).le
    linarith only [congrArg (fun z => k 7 * z) hdiff,
      mul_le_mul_of_nonneg_left h₀ hm.le,hf.delivery]
  change M 3 ≤ v * M 5
  by_contra! hbad
  have hp := (h 5).pos
  rcases le_total (M 4 - d * M 5) (M 3 - v * M 5) with h'|h'
  · obtain ⟨_,_,u,hu,hi,he⟩ := oriented_peak hk hm hy hS h 3
    norm_num [drift,hi] at he
    have hh : u 4 - M 3 ≤ (d - v) * M 5 := by linarith only [h',(hu 4).2]
    linarith only [he,mul_le_mul_of_nonneg_left hh (hk 7).le,
      mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le,
      mul_le_mul_of_nonneg_right hv hp,mul_lt_mul_of_pos_left hbad hm]
  obtain ⟨x,hx,u,hu,hi,he⟩ := oriented_peak hk hm hy hS h 4
  norm_num [drift,hi] at he
  have hr' : x 4 ≤ R := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    linarith only [ht',hS.nonneg x hx 5,hS.nonneg x hx 6,hS.nonneg x hx 7]
  have hd : k 5 * x 4 * (t - d) - k 5 * y 3 * d + k 6 * (1 / 2) + k 10 ≤ m * d :=
    free_budget hk hm hr hf (hy.1 3) (hS.nonneg x hx 4) hr'
  have hh : u 3 - M 4 ≤ 1 / 2 * M 5 := by
    linarith only [h',(hu 3).2,congrArg (fun z => z * M 5) hdiff]
  have hl : d * M 5 < M 4 := by linarith only [hbad,h']
  have hu' : u 2 - M 4 ≤ (t - d) * M 5 := by linarith only [ht,(hu 2).2,hl]
  linarith only [he,mul_le_mul_of_nonneg_left hh (hk 6).le,
    mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 5).le (hS.nonneg x hx 4)),
    mul_le_mul_of_nonneg_left (hu 5).1 (hk 10).le,
    mul_lt_mul_of_pos_left hl (mul_pos (hk 5) (hy.1 3)),mul_lt_mul_of_pos_left hl hm,
    mul_le_mul_of_nonneg_right hd hp]


/-- With rapid delivery the total phosphorylated pool contributes
at most twice the regulator cost, even for fast catalytic removal. -/
theorem fast_cost (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    {M : Row → ℝ} (h : ∀ i, Peak S (value k y i) (M i))
    {U : Filters.Index → ℝ} (hu : ∀ i, Peak S (obs y i) (U i))
    (hf : Fast k m R) :
    m ^ 2 * y 0 * (U 4 - U 6) ≤ k 1 * (2 * R * (k 10 + m)) * U 6 := by
  have hh : M 5 = U 6 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    obtain ⟨w,hw,he'⟩ := (hu 6).attained
    exact le_antisymm (he.ge.trans ((hu 6).bound x hx)) (he'.ge.trans ((h 5).bound w hw))
  obtain ⟨x,hx,he⟩ := (hu 4).attained
  have hv : U 4 ≤ M 3 := he.ge.trans ((h 3).bound x hx)
  have hp := hv.trans (fast_peak hk hm hr hy hS h hf)
  rw [hh] at hp
  have h₁ : m * (U 4 - U 6) ≤ 2 * (delivered k m * R / (R + y 3)) * U 6 := by
    have h₂ : m * ((delivered k m + k 10) / m * R / (R + y 3)) =
        (delivered k m + k 10) * R / (R + y 3) := by
      rw [← mul_div_assoc,← mul_assoc,mul_div_cancel₀ _ hm.ne']
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf.supply hr.le)
      (add_pos hr (hy.1 3)).le
    conv_rhs at h₂ => rw [add_mul,add_div]
    linarith only [mul_le_mul_of_nonneg_left hp hm.le,congrArg (fun z => z * U 6) h₂,
      mul_le_mul_of_nonneg_right h₃ (hu 6).pos]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hm (hy.1 0)).le,
    mul_le_mul_of_nonneg_right (saturated_cost hk hm hr hy) (hu 6).pos]

/-- Global stability for arbitrary sensor total under the fast delivery
conditions with no requirement that dilution dominate catalytic removal. -/
theorem fast_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hR : 0 < R)
    (hf : Fast k m R) (hsmall : 6 * k 8 * k 1 * R ≤ m ^ 2) :
    ∀ E, 0 < E → Global k m E R := by
  intro E hE
  apply feedback hk hm hE hR (L := 2 * R * (k 10 + m))
  · linarith only [mul_le_mul_of_nonneg_right hsmall (add_pos (hk 10) hm).le,
      mul_pos (sq_pos_of_pos hm) (hk 9)]
  exact fun {_ _} hy hS {_} h {_} hu => fast_cost hk hm hR hy hS h hu hf

/-- A family with arbitrarily fast catalytic removal and transfer.
The threshold of the two-capture theorem and the first saturation
test both fail throughout the indicated sensor-excess regime. -/
theorem fast_family (u E : ℝ) (hu : 2 ≤ u) (hE : 10 ≤ E) :
    let k : Fin 11 → ℝ := ![1,1,3*u,1,u,3*u,u,2*u,1/6,1,u]
    Global k 1 E 1 ∧ 1 < k 8 * k 1 * (5 * 1 + E) ∧
      k 9 + k 10 + 1 ≤ k 8 * k 1 * (5 * 1 * (k 10 + 1) + E * max 0 (k 10 - 1)) := by
  intro k
  have hp : 0 < u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> norm_num [k] <;> positivity
  have hq : u ≤ delivered k 1 := by
    norm_num [delivered,k]
    field_simp
    nlinarith
  have hf : Fast k 1 1 := by
    constructor <;> norm_num [k] at hq ⊢ <;> linarith
  refine ⟨fast_global hk one_pos one_pos hf (by norm_num [k]) E (by linarith),?_,?_⟩
  · norm_num [k]
    linarith
  norm_num [k]
  rw [max_eq_right (by linarith : 0 ≤ u - 1)]
  linarith only [hu,mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ u - 1)]

end LeanTheory.CRN.Design.Critical.Driven
