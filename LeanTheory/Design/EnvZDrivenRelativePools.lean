/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRelative

/-! # Combined donor and removal occupancy at arbitrary nucleotide ordering -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- Given a floor on every complete core, combined occupancy suffices. -/
theorem attenuated_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 20 * (y 3 + y 5) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.42 * y 4 ≤ x 4) :
    Global k m E R := by
  have hR : 0 < R := by linarith only [hr,hE]
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₃ h₅ h₇
  have hf : k 4 * y 2 = m * (y 6 + y 7 + (y 3 + y 5)) + k 10 * y 7 := by
    linarith only [h₃,h₅,GrowingPair.flux hy]
  have hyh : 280 * (y 7 + 2 * (y 3 + y 5)) ≤ y 6 + y 7 := by
    apply le_of_mul_le_mul_left _ hR
    have hi : 35 * y 0 ≤ R := by
      linarith only [he,hr,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    linarith only [hx,mul_le_mul_of_nonneg_right hi (add_pos (hy.1 6) (hy.1 7)).le]
  let β := k 10 / (k 9 + k 10)
  have hK := add_pos (hk 9) (hk 10)
  have hb : 0 < β := div_pos (hk 10) hK
  have hb' : β ≤ 1 := (div_le_one hK).mpr (by linarith only [hk 9])
  have hβ : β * (k 9 + k 10) = k 10 := div_mul_cancel₀ _ hK.ne'
  have hha : y 7 ≤ 0.04 * y 0 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hx,mul_le_mul_of_nonneg_left hp (hy.1 0).le,
      mul_pos hR (add_pos (hy.1 3) (hy.1 5)),mul_pos hR (hy.1 0)]
  have hu : 1000 * (y 3 + y 5) ≤ y 4 ∧ R ≤ 1.43 * y 4 := by
    constructor <;> linarith only [hyh,hp,ht,hy.1 3,hy.1 7,hR]
  refine relative_global hk hm hE hR hy hu.2 hh hha hu.1 hmin hb hb' hβ ?_ ?_
  · have hi : y 6 + y 7 ≤ 2 * y 6 := by
      linarith only [hyh,hy.1 3,hy.1 5,hy.1 7]
    linarith only [h₇,mul_le_mul_of_nonneg_left hx (hk 8).le,
      mul_le_mul_of_nonneg_left hi (mul_pos (hk 8) (hy.1 0)).le]
  have hb₀ := mul_pos (mul_pos hb (hk 8)) (hy.1 0)
  have hl : k 10 * y 7 ≤ β * k 8 * y 0 * y 6 := by
    linarith only [congrArg (fun t => β * t) h₇,congrArg (fun t => t * y 7) hβ,
      mul_pos (mul_pos hb hm) (hy.1 7)]
  linarith only [hl,hf,mul_pos hm (hy.1 6),
    mul_le_mul_of_nonneg_left hx (mul_pos hb (hk 8)).le,
    mul_le_mul_of_nonneg_left hyh hm.le,mul_le_mul_of_nonneg_left hyh hb₀.le,
    mul_pos hm (hy.1 7),mul_pos hb₀ (hy.1 7),mul_pos hb₀ (hy.1 6),
    mul_pos hm (add_pos (hy.1 3) (hy.1 5)),mul_pos hb₀ (add_pos (hy.1 3) (hy.1 5))]

/-- The combined occupancy criterion follows by discarding the removal term. -/
theorem relative_of_floor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hmin : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, 0.5 * y 4 ≤ x 4) :
    Global k m E R := by
  apply attenuated_floor hk hm hE hy hr hp (by linarith only [hh,hy.1 7,hy.1 3,hy.1 5]) hx
  intro S hS x hz
  linarith only [hmin hS x hz,hy.1 4]

/-- Any available upper bound for ADP stock suffices. -/
theorem relative_pools (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    {W : ℝ} (hw : W ≤ 1.8 * y 0) (hc : Sensor.ratio k * W ≤ 0.29 * R)
    (hs : ∀ {S : Set State}, Core k m E R S → ∀ x ∈ S, x 0 + x 7 ≤ W) :
    Global k m E R := by
  apply relative_of_floor hk hm hE hy hr hp hh hx
  intro S hS x hx'
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  exact potential_floor hk hm hy hS hr hp (fun z hz => (hs hS z hz).trans hw)
    (fun z hz => (mul_le_mul_of_nonneg_left (hs hS z hz) hα.le).trans hc) hx'

/-- At high ADP occupancy the total sensor concentration suffices. -/
theorem relative_total (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hw : E ≤ 1.8 * y 0) (hc : Sensor.ratio k * E ≤ 0.29 * R) :
    Global k m E R := by
  apply relative_pools hk hm hE hy hr hp hh hx hw hc
  intro S hS x hx'
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx') 0
  linarith only [he,hS.nonneg x hx' 1,hS.nonneg x hx' 2,hS.nonneg x hx' 3,hS.nonneg x hx' 5]

/-- Alternatively bound ADP occupancy by the association and exit rates. -/
theorem relative_fraction (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hh : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (hx : 8 * R * (y 7 + 2 * (y 3 + y 5)) ≤ y 0 * (y 6 + y 7))
    (hw : adpFraction k m R * E ≤ 1.8 * y 0)
    (hc : Sensor.ratio k * (adpFraction k m R * E) ≤ 0.29 * R) :
    Global k m E R := by
  apply relative_pools hk hm hE hy hr hp hh hx hw hc
  intro S hS x hx'
  exact adp_stock hk hm.le (by linarith only [hr,hE]) hS hx'

end LeanTheory.CRN.Design.Critical.Driven
