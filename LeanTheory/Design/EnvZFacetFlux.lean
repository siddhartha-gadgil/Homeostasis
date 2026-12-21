/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFacetFamily

/-! # The removal flux in place of the catalytic rate -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Facet

open Phase Sensor Set Real Energy


variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}

/-- Compare steady removal to growth in units of free phosphorylated output. -/
theorem balance (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hh : 16 * y 7 ≤ y 0)
    (hl : 8.4 * E ≤ y 6 + y 7)
    (hf : 24 * k 10 * y 7 ≤ m * (y 6 + y 7)) :
    k 8 * β k * y 6 * y 0 ≤ 0.05 * m * y 6 ∧
    m * (y 6 - ratio k * (y 0 + y 7)) + k 8 * β k * y 6 * y 0 ≤ k 0 * ratio k * y 0 ∧
    k 0 * ratio k * y 0 + m * ratio k * (y 0 + y 7) ≤ 1.18 * m * y 6 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hx : y 0 + y 7 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hK := add_pos (hk 9) (hk 10)
  have hb : β k ≤ 1 := (div_le_one hK).mpr (le_add_of_nonneg_left (hk 9).le)
  have hid : (k 9 + k 10) * β k = k 10 := mul_div_cancel₀ _ hK.ne'
  have hv : k 8 * β k * y 6 * y 0 ≤ 0.05 * m * y 6 := by
    linarith only [hf,congrArg (fun t => t * y 7) hid,congrArg (fun t => β k * t) h₇,
      mul_le_mul_of_nonneg_left hb (mul_pos hm (hy.1 7)).le,
      mul_le_mul_of_nonneg_left (show 130 * y 7 ≤ y 6 by linarith only [hh,hx,hl,hE]) hm.le,
      mul_pos hm (hy.1 7)]
  have drift := potential_drift hk m E R y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at drift
  have hτ : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr
    (le_add_of_nonneg_right (hk 4).le)
  have hlo : y 6 - ratio k * (y 0 + y 7) ≤ D k y := by
    unfold D Cut.total H A Z T
    linarith only [hy.1 3,hy.1 5,mul_le_mul_of_nonneg_right hb (hy.1 7).le,
      mul_le_mul_of_nonneg_right hτ (hy.1 2).le]
  have hu : D k y + ratio k * (y 0 + y 7) ≤ 1.13 * y 6 := by
    unfold D Cut.total H A Z T
    linarith only [he,hh,hx,hl,hE,hy.1 0,hy.1 1,
      mul_pos (coeff hk).2.1 (hy.1 2),mul_pos (coeff hk).2.2.1 (hy.1 7)]
  exact ⟨hv,by linarith only [drift,mul_le_mul_of_nonneg_left hlo hm.le],
    by linarith only [drift,hv,mul_le_mul_of_nonneg_left hu hm.le]⟩

/-- At high competition the return estimate closes directly. -/
theorem highCompetition (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hr : 0 < R)
    (hy : Growth.PositiveSteady k m E R y) (hh : 16 * y 7 ≤ y 0)
    (hr' : R ≤ 4.3 * y 6) (hl : 0.8 * y 6 ≤ ratio k * (y 0 + y 7))
    (hf : (k 10 + k 0 * ratio k) * y 7 ≤ 0.074 * m * y 6) :
    Global k m E R := by
  have ha := (coeff hk).1
  let c := (k 10 + k 0 * ratio k) / m
  have hc : 0 < c := div_pos (add_pos (hk 10) (mul_pos (hk 0) ha)) hm
  have hd : m * c = k 10 + k 0 * ratio k := mul_div_cancel₀ _ hm.ne'
  have ho : k 10 ≤ m * c := by linarith only [hd,mul_pos (hk 0) ha]
  have hb := hd.ge
  have hw : Driven.Bounds k m c c c c c := by
    constructor <;> (try simp only [sub_self,mul_zero,zero_add,add_zero]) <;>
      first | exact hb | exact ho | exact le_rfl
  have hv : c * y 7 ≤ 0.074 * y 6 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hf,congrArg (fun t => t * y 7) hd]
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hq := add_pos (add_pos (hk 9) (hk 10)) hm
  have ht : k 8 * y 0 * c ≤ 0.074 * (k 9 + k 10 + m) := by
    apply le_of_mul_le_mul_right _ (hy.1 6)
    linarith only [congrArg (fun t => c * t) h₇,mul_le_mul_of_nonneg_left hv hq.le]
  have hu : 2 * R ≤ 11.5 * ratio k * y 0 := by
    linarith only [hr',hl,mul_le_mul_of_nonneg_left hh ha.le,mul_pos ha (hy.1 0)]
  have hs : R * max 0 ((c + c) / ratio k - 1) ≤ 11.5 * y 0 * c := by
    refine le_trans (mul_le_mul_of_nonneg_left (max_le
      (div_pos (add_pos hc hc) ha).le (sub_le_self _ zero_le_one)) hr.le) ?_
    rw [← mul_div_assoc,div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right hu hc.le]
  apply Driven.close hk hm hE hr hy hw
  linarith only [ht,hq,mul_le_mul_of_nonneg_left hs (hk 8).le,mul_pos (hk 8) (hy.1 0)]


/-- Low occupancy and at most one catalytic removal per 25 forward transfers. -/
theorem transfer (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hh : 16 * y 7 ≤ y 0) (hf : 25 * k 10 * y 7 ≤ k 7 * y 5) :
    Global k m E R := by
  have hL : 8.4 * E ≤ y 6 + y 7 := by linarith only [hl,hR]
  by_cases hc : ratio k ≤ 2 ∨ k 10 ≤ 15 * m
  · exact catalytic hk hm hE hy hR hL hu hh hc
  push Not at hc
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have hx : y 0 + y 7 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5]
  have hp : 8 * E ≤ y 6 := by linarith only [hh,hx,hL,hE]
  have hv : 2 * R ≤ 3 * y 4 := by
    linarith only [hr,he,hR,hu,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have h₀ : 0 < R := by linarith only [hR,hE]
  have hd : 24 * k 10 * y 7 ≤ m * (y 6 + y 7) := by
    linarith only [hf,GrowingPair.flux hy]
  obtain ⟨hb,hs,ht'⟩ := balance hk hm hE hy hh hL hd
  have ho : k 10 * y 7 ≤ 0.05 * m * y 6 := by
    linarith only [hd,mul_le_mul_of_nonneg_left
      (show 130 * y 7 ≤ y 6 by linarith only [hh,hx,hL,hE]) hm.le,mul_pos hm (hy.1 7)]
  have ha := (coeff hk).1
  have hg := mul_pos (hk 0) ha
  have hn := mul_le_mul_of_nonneg_left hh hg.le
  rcases le_total (0.8 * y 6) (ratio k * (y 0 + y 7)) with hl'|hl'
  · apply highCompetition hk hm hE h₀ hy hh (by linarith only [hl,hh,hx,hR,hE]) hl'
    linarith only [ho,ht',hn,mul_le_mul_of_nonneg_left hl' hm.le,mul_pos hm (hy.1 6)]
  have hY := Growth.Y_pos hk
  let θ := y 6 / Growth.Y k
  let ρ := k 8 * Growth.Y k / (k 9 + k 10)
  have hθ : θ * Growth.Y k = y 6 := div_mul_cancel₀ _ hY.ne'
  have hK := add_pos (hk 9) (hk 10)
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hq := add_pos hK hm
  have h₁ : 16 * k 8 * y 6 ≤ k 9 + k 10 + m := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [h₇,mul_le_mul_of_nonneg_left hh hq.le]
  have h₃ : 12 * k 8 * y 6 ≤ k 9 + k 10 := by linarith only [h₁,hc.2,hk 9,hm]
  have h₂ : 5 * k 8 * β k * y 6 ≤ k 0 * ratio k := by
    apply le_of_mul_le_mul_right _ (hy.1 0)
    linarith only [hs,hb,mul_le_mul_of_nonneg_left hl' hm.le]
  have h₄ : θ ≤ 0.2 := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [h₂,congrArg (fun t => θ * t) (identities hk).2.2,
      congrArg (fun t => k 8 * β k * t) hθ]
  have c : Regime k E θ ρ y :=
    ⟨(div_pos (hy.1 6) hY).le,h₄,div_pos (mul_pos (hk 8) hY) hK,
      div_mul_cancel₀ _ hK.ne',hθ.symm,h₃,hp,hc.1.le⟩
  have hf' : (k 10 + k 0 * ratio k) * y 7 ≤ 0.13 * m * y 6 := by
    linarith only [ho,ht',hn,mul_pos hm (hy.1 6),
      mul_pos (mul_pos hm ha) (add_pos (hy.1 0) (hy.1 7))]
  apply averaged hk hm hE h₀ hy hv c
  apply lt_of_mul_lt_mul_right _ (hy.1 6).le
  linarith only [congrArg (fun t => (k 10 + k 0 * ratio k) * t) h₇,
    mul_le_mul_of_nonneg_left hh (mul_pos (mul_pos (hk 8) (add_pos (hk 10) hg)) (hy.1 6)).le,
    mul_le_mul_of_nonneg_left hf' hq.le,
    mul_lt_mul_of_pos_right (show 15 * m < k 9 + k 10 by linarith only [hc.2,hk 9])
      (mul_pos hm (hy.1 6)),mul_pos (mul_pos hm hm) (hy.1 6)]


/-- A concentration-only test at common growth and common kinetics. -/
theorem pairedTransfer {z : State} {U V : ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hz : Growth.PositiveSteady k m U V z)
    (hd : y 5 * z 7 ≠ z 5 * y 7) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hu : y 6 + y 7 ≤ 0.30 * R)
    (hh : 16 * y 7 ≤ y 0)
    (hf : 24 * GrowingPair.exitRate (GrowingPair.observe E y) (GrowingPair.observe U z) *
      y 7 ≤ y 6 + y 7) : Global k m E R := by
  rw [GrowingPair.exit_identity hm hy hz hd] at hf
  apply transfer hk hm hE hy hR hl hu hh
  linarith only [GrowingPair.flux hy,mul_le_mul_of_nonneg_left hf hm.le,
    congrArg (fun t => t * y 7) (mul_div_cancel₀ (k 10) hm.ne')]

end LeanTheory.CRN.Design.Critical.Copy.Center.Facet
