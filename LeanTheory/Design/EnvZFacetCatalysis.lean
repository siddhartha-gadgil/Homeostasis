/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetGlobal

/-! # A catalytic threshold independent of reversible dissociation -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- A small complex relative to the ADP-bound pool bounds both feedback
coefficients, even with arbitrarily fast dissociation. -/
theorem occupancy (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hh : 16 * y 7 ≤ y 0)
    (ho : k 10 ≤ 15 * m) :
    16 * k 8 * y 6 ≤ k 9 + k 10 + m ∧ k 8 * β k * y 6 ≤ m := by
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hu : 16 * k 8 * y 6 ≤ k 9 + k 10 + m := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [h₇,mul_le_mul_of_nonneg_left hh
      (add_pos (add_pos (hk 9) (hk 10)) hm).le]
  have hK := add_pos (hk 9) (hk 10)
  have hb : β k ≤ 1 := (div_le_one hK).mpr (le_add_of_nonneg_left (hk 9).le)
  have he : (k 9 + k 10) * β k = k 10 := mul_div_cancel₀ _ hK.ne'
  exact ⟨hu,by linarith only [he,ho,mul_le_mul_of_nonneg_left hb hm.le,
    mul_le_mul_of_nonneg_right hu (coeff hk).2.2.1.le]⟩

theorem flow_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hh : 16 * y 7 ≤ y 0)
    (ho : k 10 ≤ 15 * m) (hu : 8 * E ≤ y 6)
    (hs : 12 * k 8 * y 6 ≤ k 9 + k 10) :
    3 * k 8 * (k 10 + k 0 * ratio k) * (y 0 + y 7) < m * (k 9 + k 10) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hx : y 0 + y 7 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hd : D k y ≤ y 6 + y 7 + E := by
    unfold D Cut.total H A Z T
    obtain ⟨ha,hτ,hb,_⟩ := coeff hk
    linarith only [he,hy.1 0,hy.1 1,hy.1 7,mul_pos hτ (hy.1 2),mul_pos hb (hy.1 7),
      mul_pos ha (add_pos (hy.1 0) (hy.1 7))]
  have drift := potential_drift hk m E R y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at drift
  have hf : k 0 * ratio k * y 0 ≤ 1.25 * m * y 6 := by
    linarith only [drift,mul_le_mul_of_nonneg_left hd hm.le,
      mul_le_mul_of_nonneg_left hu hm.le,mul_le_mul_of_nonneg_left hx hm.le,
      mul_le_mul_of_nonneg_right (occupancy hk hm hy hh ho).2 (hy.1 0).le]
  have hb : (k 10 + k 0 * ratio k) * (y 0 + y 7) ≤ 3.25 * m * y 6 := by
    linarith only [hf,mul_le_mul_of_nonneg_left hh (mul_pos (hk 0) (coeff hk).1).le,
      mul_le_mul_of_nonneg_right ho (add_pos (hy.1 0) (hy.1 7)).le,
      mul_le_mul_of_nonneg_left hu hm.le,mul_le_mul_of_nonneg_left hx hm.le,mul_pos hm (hy.1 6)]
  linarith only [mul_le_mul_of_nonneg_left hb (hk 8).le,mul_le_mul_of_nonneg_left hs hm.le,
    mul_pos (mul_pos hm (hk 8)) (hy.1 6)]

/-- Above the slow-exit range, distinguish productive from reversible exits. -/
theorem rapid (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hr' : 2 * R ≤ 3 * y 4)
    (hh : 16 * y 7 ≤ y 0) (ho : k 10 ≤ 15 * m) (hu : 8 * E ≤ y 6)
    (hK : 3 * m ≤ k 9 + k 10) (ha : 2 ≤ ratio k)
    (hs : 5 * m ≤ k 0 * ratio k) : Global k m E R := by
  have hY := Growth.Y_pos hk
  let θ := y 6 / Growth.Y k
  let ρ := k 8 * Growth.Y k / (k 9 + k 10)
  have hθ : θ * Growth.Y k = y 6 := div_mul_cancel₀ _ hY.ne'
  have hp := add_pos (hk 9) (hk 10)
  obtain ⟨h₁,h₂⟩ := occupancy hk hm hy hh ho
  have h₃ : 12 * k 8 * y 6 ≤ k 9 + k 10 := by linarith only [h₁,hK]
  have h₄ : θ ≤ 0.2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (hk 0) (coeff hk).1)
    linarith only [hs,h₂,congrArg (fun t => θ * t) (identities hk).2.2,
      congrArg (fun t => k 8 * β k * t) hθ]
  have c : Regime k E θ ρ y :=
    ⟨(div_pos (hy.1 6) hY).le,h₄,div_pos (mul_pos (hk 8) hY) hp,
      div_mul_cancel₀ _ hp.ne',hθ.symm,h₃,hu,ha⟩
  exact averaged hk hm hE hr hy hr' c (flow_bound hk hm hy hh ho hu h₃)

/-- At slow supply a large pool forces high competition. -/
theorem limited (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hh : 16 * y 7 ≤ y 0)
    (ho : k 10 ≤ 15 * m) (hu : 8 * E ≤ y 6)
    (hs : k 0 * ratio k ≤ 5 * m) : Global k m E R := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hx : y 0 + y 7 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have drift := potential_drift hk m E R y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at drift
  obtain ⟨ha,_,hb,_⟩ := coeff hk
  have hd : D k y ≤ 5 * E := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [drift,mul_le_mul_of_nonneg_right hs (hy.1 0).le,
      mul_pos (mul_pos (mul_pos (hk 8) hb) (hy.1 0)) (hy.1 6),
      mul_le_mul_of_nonneg_left hx hm.le,mul_pos hm (hy.1 7)]
  have hβ : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr
    (le_add_of_nonneg_left (hk 9).le)
  have hτ : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr
    (le_add_of_nonneg_right (hk 4).le)
  unfold D Cut.total H A Z T at hd
  have hα : 3 ≤ ratio k := by
    apply le_of_mul_le_mul_right _ hE
    linarith only [hd,hu,hy.1 3,hy.1 5,mul_le_mul_of_nonneg_left hx ha.le,
      mul_le_mul_of_nonneg_right hβ (hy.1 7).le,mul_le_mul_of_nonneg_right hτ (hy.1 2).le]
  apply return_bound hk hm hE hr hy (c := 20) (by linarith only [hs,ho])
  have hv : 2 * 20 / ratio k ≤ 13.4 :=
    (div_le_iff₀ ha).mpr (by linarith only [hα])
  linarith only [(occupancy hk hm hy hh ho).1,mul_le_mul_of_nonneg_left hv
    (mul_pos (hk 8) (hy.1 6)).le,mul_le_mul_of_nonneg_left hu (hk 8).le,mul_pos (hk 8) (hy.1 6)]

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
