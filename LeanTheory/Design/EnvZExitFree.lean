/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPoolTilt

/-! # Stability at sparse occupancy with no comparison of chemical exit to growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center.Pool

open Phase Sensor Damping


variable {k : Fin 11 → ℝ} {m E R γ : ℝ} {x : State}

/-- A sizable phosphorylated pool requires adequate phosphate supply. -/
theorem supply (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 35 * E ≤ R) (hl : 0.24 * R ≤ x 6 + x 7)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (ha : γ * ratio k * E ≤ R / 35) : 5 * m ≤ k 0 * ratio k := by
  have ht : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E :=
    congrFun (equilibrium_totals hm x hx.2) 0
  have hX := add_pos (hx.1 0) (hx.1 7)
  have hu : x 0 + x 7 + x 1 ≤ E := by linarith only [ht,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨hr,_,hb,_⟩ := coeff hk
  have hv : ratio k * (x 0 + x 7) ≤ 2 * (R / 35) := by
    rcases hg with h|h
    · rw [h] at ha
      linarith only [ha,mul_le_mul_of_nonneg_left
        (show x 0 + x 7 ≤ E by linarith only [hu,hx.1 1]) hr.le]
    have hp := add_pos hX (hx.1 1)
    have hγ := (div_pos hX hp).trans_le h
    have h₁ := ((div_le_iff₀ hp).mp h).trans (mul_le_mul_of_nonneg_left hu hγ.le)
    linarith only [ha,mul_le_mul_of_nonneg_left h₁ hr.le,hE,hR]
  have hβ : β k ≤ 1 := by
    unfold β
    exact (div_le_one (add_pos (hk 9) (hk 10))).mpr (le_add_of_nonneg_left (hk 9).le)
  have hτ : τ k ≤ 1 := by
    unfold τ
    exact (div_le_one (add_pos (hk 3) (hk 4))).mpr (le_add_of_nonneg_right (hk 4).le)
  have hd : 5 * E ≤ D k x := by
    unfold D Cut.total H A Z T
    linarith only [hl,hR,hv,hx.1 3,hx.1 5,hu,hx.1 0,hx.1 1,hE,
      mul_le_mul_of_nonneg_right hβ (hx.1 7).le,mul_le_mul_of_nonneg_right hτ (hx.1 2).le]
  have drift := potential_drift hk m E R x
  rw [show velocity k m E R x = 0 from funext hx.2,
    show D k 0 = 0 by simp [D,Cut.total,H,A,Z,T]] at drift
  apply le_of_mul_le_mul_right _ hE
  linarith only [drift,mul_le_mul_of_nonneg_left hd hm.le,
    mul_le_mul_of_nonneg_left (show x 0 ≤ E by linarith only [hu,hx.1 7,hx.1 1])
      (mul_pos (hk 0) hr).le,mul_pos (mul_pos (mul_pos (hk 8) hb) (hx.1 0)) (hx.1 6)]

/-- If at most one ADP-loaded sensor in 65 is complexed, slow chemical exit
forces weak association at equilibrium. -/
theorem slow (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 35 * E ≤ R) (hl : 0.24 * R ≤ x 6 + x 7) (hh : 64 * x 7 ≤ x 0)
    (hs : k 9 + k 10 ≤ 0.9 * m) : 8 * k 8 * R ≤ m := by
  have ht : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E :=
    congrFun (equilibrium_totals hm x hx.2) 0
  have hy : 15.2 * R ≤ 64 * x 6 := by
    linarith only [hR,hl,hh,ht,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]
  have h₇ := hx.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_right _ (hx.1 0)
  linarith only [h₇,mul_le_mul_of_nonneg_right hs (hx.1 7).le,
    mul_le_mul_of_nonneg_left hy (mul_pos (hk 8) (hx.1 0)).le,
    mul_le_mul_of_nonneg_left hh hm.le]

/-- No separate lower or upper bound on either removal exit rate. -/
theorem exit_free (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ x 6 + x 7) (hu : x 6 + x 7 ≤ 0.30 * R)
    (hh : 64 * x 7 ≤ x 0)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (ha : γ * ratio k * E ≤ R / 35) : Global k m E R := by
  have hr : 0 < R := by linarith only [hE,hR]
  rcases le_total (k 9 + k 10) (0.9 * m) with hs|hs
  · have ht := slow hk hm hx hR hl hh hs
    exact tilted_global hk hm hE hr (by
      linarith only [ht,mul_le_mul_of_nonneg_left hR (hk 8).le,mul_pos (hk 8) hE])
      ht (supply hk hm hE hx hR hl hg ha)
  apply global_of_class hm
  apply scaled_sparse k m E R ((x 6 + x 7) / R) γ (1 / 65) x hk hm.le hE hx
    (equilibrium_totals hm x hx.2) (W := R / 35) (by linarith) (by linarith)
    (div_mul_cancel₀ _ hr.ne').symm
    ((le_div_iff₀ hr).mpr hl) ((div_le_iff₀ hr).mpr (by linarith))
    hg ?_ (by norm_num) ha ?_
  · rw [div_le_iff₀ (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))]
    linarith only [hh,hx.1 1]
  linarith only [mul_le_mul_of_nonneg_left hu hm.le,mul_pos hm (hx.1 7),
    mul_le_mul_of_nonneg_left hR hm.le,mul_le_mul_of_nonneg_right hs hr.le,
    mul_pos (hk 9) hE,mul_pos hm hr]

end LeanTheory.CRN.Design.Critical.Copy.Center.Pool
