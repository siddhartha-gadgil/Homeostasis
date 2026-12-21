/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTransit

/-! # Small excursions of the donor pool when most sensor is free -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Control donor excursions without a factor growing with regulator abundance. -/
theorem scaled_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hz : 0.95 * E ≤ y 1) (hr : E ≤ 0.043 * y 4)
    {σ : ℝ} (hσ : 1 ≤ σ) (hl : 3.5 * y 7 * σ ≤ y 1)
    (hv : E * M 4 ≤ 0.675 * y 4 * σ * M 6) :
    y 1 * (M 0 - M 6) ≤ 3.5 * y 0 * σ * M 6 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hs : 19 * (y 0 + y 7) ≤ y 1 := by linarith only [he,hz,hy.1 2,hy.1 3,hy.1 5]
  have hp : (y 3 + y 5) / y 1 ≤ 1 / 19 := by
    rw [div_le_iff₀ (hy.1 1)]
    linarith only [he,hz,hy.1 0,hy.1 2,hy.1 7]
  have ht : y 2 / y 1 ≤ 1 / 19 := by
    rw [div_le_iff₀ (hy.1 1)]
    linarith only [he,hz,hy.1 0,hy.1 3,hy.1 5,hy.1 7]
  obtain ⟨x,hx,hmx⟩ := (h 1).attained
  have hZ : M 1 ≤ M 0 + M 2 + M 3 := by
    have hc := conservation hm hy hS hx
    have ha := abs_le.mp ((h 0).bound x hx)
    have hb := abs_le.mp ((h 2).bound x hx)
    have hd := abs_le.mp ((h 3).bound x hx)
    rw [← hmx,abs_le]
    constructor <;> linarith only [hc,ha.1,ha.2,hb.1,hb.2,hd.1,hd.2]
  have h₀ := hy.2 0
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₇
  have ha : k 1 * y 1 = (k 0 + m) * y 0 + m * y 7 := by linarith only [h₀,h₇]
  have hb : 19 * k 1 ≤ k 0 + m := by
    apply le_of_mul_le_mul_right _ (hy.1 1)
    linarith only [ha,mul_le_mul_of_nonneg_left hs (add_pos (hk 0) hm).le,mul_pos (hk 0) (hy.1 7)]
  have hX : 19 * (M 0 - M 6) ≤ 2 * M 3 := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
    linarith only [stock_release hk hm hy hS h,mul_le_mul_of_nonneg_right hb (h 3).pos,
      mul_nonneg hm.le (h 6).pos]
  have hw : E * (M 4 + M 5) / y 4 ≤ 0.675 * σ * M 6 + 0.043 * M 5 := by
    rw [div_le_iff₀ (hy.1 4)]
    linarith only [hv,mul_le_mul_of_nonneg_right hr (h 5).pos]
  obtain ⟨hc,hu,hT⟩ := transit_split hk hm hy hS h
  have hU : M 3 ≤ 1.75 * σ * M 6 := by
    linarith only [hc,hu,hT,hZ,hX,hw,mul_le_mul_of_nonneg_right hσ (h 6).pos,
      (h 6).pos,mul_le_mul_of_nonneg_right hp (h 1).pos,
      mul_le_mul_of_nonneg_right ht (h 1).pos]
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  linarith only [mul_le_mul_of_nonneg_left (stock_release hk hm hy hS h) (hy.1 1).le,
    mul_le_mul_of_nonneg_left hU (mul_pos (hk 1) (hy.1 1)).le,
    congrArg (fun t => t * σ * M 6) ha,mul_le_mul_of_nonneg_right
      hl (mul_nonneg hm.le (h 6).pos)]


/-- Unit scale for the donor stock comparison. -/
theorem reserve_stock (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hz : 0.95 * E ≤ y 1) (hr : E ≤ 0.043 * y 4)
    (hv : E * M 4 ≤ 0.675 * y 4 * M 6) :
    y 1 * (M 0 - M 6) ≤ 3.5 * y 0 * M 6 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  simpa using scaled_stock hk hm hy hS h hz hr (σ := 1) le_rfl
    (by linarith only [he,hz,hy.1 0,hy.1 2,hy.1 3,hy.1 5,hy.1 7]) (by simpa using hv)

/-- The stationary transfer balance bounds the remaining input to the filter. -/
theorem reserve_cost (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hR : 35 * E ≤ R) (hz : 0.95 * E ≤ y 1)
    (ho : k 10 * E ≤ 0.30 * m * (y 6 + y 7)) :
    let w := (productive k + k 10) / m
    E ≤ 0.043 * y 4 ∧ E * w ≤ 0.675 * y 4 ∧
    (3.5 * R + y 1 * w) * y 7 < y 6 * y 1 := by
  intro w
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hs : y 1 + y 7 ≤ E := by linarith only [he,hy.1 0,hy.1 2,hy.1 3,hy.1 5]
  have h₁ : 2 * R ≤ 3 * y 4 := by
    linarith only [hu,hE,hR,hr,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have hw : m * w = productive k + k 10 := mul_div_cancel₀ _ hm.ne'
  have hc : y 1 * w ≤ 1.425 * (y 6 + y 7) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [free_supply hk hm hy,ho,mul_le_mul_of_nonneg_left hs (hk 10).le,
      mul_le_mul_of_nonneg_left (show 8 * E ≤ y 6 + y 7 by linarith only [hl,hR,hE]) hm.le,
      congrArg (fun t => t * y 1) hw]
  have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have hp : 0 < w := div_pos (add_pos hq (hk 10)) hm
  refine ⟨by linarith only [h₁,hR,hE],by
    linarith only [mul_le_mul_of_nonneg_right hz hp.le,hc,hu,h₁],?_⟩
  have ha : 3.5 * R + y 1 * w < 19 * y 6 := by
    linarith only [hc,hl,hs,hz,hR,hE]
  linarith only [mul_lt_mul_of_pos_right ha (hy.1 7),
    mul_le_mul_of_nonneg_left (show 19 * y 7 ≤ y 1 by linarith only [hs,hz]) (hy.1 6).le]


/-- A stock comparison allowing a non-unit scale for the complex peak. -/
theorem scaled_return (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hz' : 0.95 * E ≤ y 1)
    (hr₀ : E ≤ 0.043 * y 4) {σ : ℝ} (hσ : 1 ≤ σ) (hl : 3.5 * y 7 * σ ≤ y 1)
    (hc : E * ((productive k + k 10) / m) ≤ 0.675 * y 4 * σ)
    (hf : (3.5 * σ * R + y 1 * ((productive k + k 10) / m)) * y 7 < y 6 * y 1) :
    Global k m E R := by
  let c := (productive k + k 10) / m
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (add_pos (hk 9) (hk 10)) hm
  have hsmall : (3.5 * σ * R + y 1 * c) * k 8 * y 0 < (k 9 + k 10 + m) * y 1 := by
    apply lt_of_mul_lt_mul_right _ (hy.1 6).le
    linarith only [mul_lt_mul_of_pos_left hf hK,
      congrArg (fun t => (3.5 * σ * R + y 1 * c) * t) h₇]
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ w hw
  obtain ⟨M,h⟩ := peaks_exist hS ⟨w,hw⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨w,hw⟩ y
  have hV : U 4 ≤ c * U 6 := by
    obtain ⟨x,hx,he⟩ := (hu 4).attained
    obtain ⟨v,hv,he'⟩ := (h 5).attained
    have h₅ : M 5 ≤ U 6 := he'.ge.trans ((hu 6).bound v hv)
    have hq : 0 < productive k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
    exact he.ge.trans (((h 3).bound x hx).trans
      ((comparison hk hm hy hS h (flat hk hm)).2.2.2.1.trans
        (mul_le_mul_of_nonneg_left h₅ (div_pos (add_pos hq (hk 10)) hm).le)))
  have hX := scaled_stock hk hm hy hS hu hz' hr₀ hσ hl (by
    linarith only [mul_le_mul_of_nonneg_left hV hE.le,mul_le_mul_of_nonneg_right hc (hu 6).pos])
  have hh : U 6 = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hu 6).pos (Ne.symm hn)
    obtain ⟨x,hx,u,hb,hi,he⟩ := oriented hm hy hS hu 6
    norm_num [rhs,hi] at he
    have hr : x 6 ≤ R := by
      have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
      linarith only [ht',hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]
    have h₀ : y 1 * (u 0 - U 6) ≤ 3.5 * y 0 * σ * U 6 := by
      linarith only [hX,mul_le_mul_of_nonneg_left (hb 0).2 (hy.1 1).le]
    have h₄ : u 4 ≤ c * U 6 := (hb 4).2.trans hV
    have ht₀ := mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 1)
    linarith only [congrArg (fun t => y 1 * t) he,
      mul_le_mul_of_nonneg_left h₀ (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
      mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos (mul_pos (hk 8) (hy.1 0))
        (zero_lt_one.trans_le hσ)) hp).le,
      mul_le_mul_of_nonneg_left h₄ ht₀.le,mul_pos ht₀ hp,mul_lt_mul_of_pos_right hsmall hp]
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hh)) (h 5).pos
  obtain ⟨ha,hz',ht,hv,hd⟩ := comparison hk hm hy hS h (flat hk hm)
  rw [hz,mul_zero] at ha hz' ht hv hd
  apply recover hk hm hy hS hw
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound w hw).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le

/-- With most sensor free the transfer filter replaces a separate
measurement of the removal complex. -/
theorem reserve_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu' : y 6 + y 7 ≤ 0.30 * R)
    (hz' : 0.95 * E ≤ y 1)
    (ha : Sensor.ratio k ≤ 20 ∨ k 10 * E ≤ 0.30 * m * (y 6 + y 7)) :
    Global k m E R := by
  have hR : 0 < R := by linarith only [hr',hE]
  by_cases ho : k 10 * E ≤ 0.30 * m * (y 6 + y 7)
  · obtain ⟨hr₀,hc,hf⟩ := reserve_cost hk hm hE hy hl hu' hr' hz' ho
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    apply scaled_return hk hm hE hR hy hz' hr₀ (σ := 1) le_rfl
    · linarith only [he,hz',hy.1 0,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    · simpa using hc
    · simpa using hf
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  apply Copy.Center.global_of_class hm
  apply sparse_global k m E R ((y 6 + y 7) / R) (1 / 20) (1 / 20) y hk hm.le hE hy ht hr'
    (div_mul_cancel₀ _ hR.ne').symm ((le_div_iff₀ hR).mpr hl)
    ((div_le_iff₀ hR).mpr (by linarith only [hu'])) (Or.inr (by
      rw [div_le_iff₀ (add_pos (add_pos (hy.1 0) (hy.1 7)) (hy.1 1))]
      linarith only [he,hz',hy.1 2,hy.1 3,hy.1 5]))
  · rw [div_le_iff₀ (add_pos (add_pos (hy.1 0) (hy.1 7)) (hy.1 1))]
    linarith only [he,hz',hy.1 0,hy.1 2,hy.1 3,hy.1 5]
  · norm_num
  · linarith only [ha.resolve_right ho]
  linarith only [lt_of_not_ge ho,mul_pos (hk 9) hE,mul_le_mul_of_nonneg_left
    (show 5 * E ≤ y 6 + y 7 by linarith only [hl,hr',hE]) hm.le,mul_pos hm (hy.1 7)]

end LeanTheory.CRN.Design.Critical.Driven
