/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSmallGain

/-! # Compensation for the removal complex in the sensor gain -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor.Share

/-- The decrease of the centered width offsets the cost of the transfer share. -/
theorem offset (z D a b n ρ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hd : 0 ≤ D) (hd' : D ≤ 1 / 2) (ha : 0 ≤ a) (hb : a ≤ 5 * b) (hn : a ≤ n) :
    loopGain a b n (1/4*(2-z)) (1+z-2*z*D) 1 (1+z+ρ) (2+z) ≤
      (1.5-D)*a + 6.5*b + n*(3+ρ) := by
  have h := sub_nonneg.mpr hz'
  have h₁ := mul_nonneg ha h
  have h₂ := mul_nonneg (show 0 ≤ b by linarith) (mul_nonneg hz hd)
  unfold loopGain
  linarith only [h₁,h₂,mul_nonneg ha (sq_nonneg (2-z)),
    mul_nonneg ha hd,mul_le_mul_of_nonneg_right hn h,
    mul_le_mul_of_nonneg_right hb h,mul_le_mul_of_nonneg_left hd' h₁]

/-- Test data for a range of measured phosphorylation fractions. -/
structure Band (E R y r h ρ Y a b n t : ℝ) : Prop where
  pool : y + E ≤ ρ * R
  low : 0 ≤ ρ
  high : ρ ≤ 1
  floor : Y * E ≤ y + max 0 (h - E/2)
  reg : E ≤ b * r
  pos : 0 ≤ a
  slope : 0 ≤ t
  intercept : 1 ≤ a * Y
  tilt : a ≤ t * (Y - 1/2)
  compare : a + t/2 ≤ 5*b
  order : a ≤ n
  norm : a^2 + b^2 ≤ n^2
  loss : t * (4.5+ρ) ≤ a
  gain : 1.012 * (1.5*a + 6.5*b + n*(3+ρ)) < 1

theorem band_gain (E R y r h ρ Y a b n t z : ℝ) (hE : 0 < E) (hy : 0 < y)
    (hr : 0 < r) (hh : h ≤ E) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (g : Band E R y r h ρ Y a b n t) :
    let D := max 0 (h - E/2) / E
    let A := a + t*D
    let N := n + t*D
    1/y ≤ A/E ∧ 1/r ≤ b/E ∧ 0 ≤ N/E ∧ (A/E)^2 + (b/E)^2 ≤ (N/E)^2 ∧
    1.012 * loopGain (A/E) (b/E) (N/E) (1/4*(2-z)) ((1+z-2*z*D)*E) E
      ((1+z)*E + ρ*E) ((1+z)*E + E) < 1 := by
  intro D A N
  have hd : 0 ≤ D := div_nonneg (le_max_left _ _) hE.le
  have hd' : D ≤ 1/2 := (div_le_iff₀ hE).mpr (max_le (by linarith) (by linarith))
  have ht := g.slope
  have ha := g.pos
  have hn := g.order
  have hA : 0 ≤ A := add_nonneg ha (mul_nonneg ht hd)
  have hN : A ≤ N := add_le_add hn le_rfl
  have hb : A ≤ 5*b := by
    unfold A
    linarith only [g.compare,mul_le_mul_of_nonneg_left hd' ht]
  refine ⟨?_,(div_le_div_iff₀ hr hE).mpr (by simpa using g.reg),
    div_nonneg (hA.trans hN) hE.le,?_,?_⟩
  · apply (div_le_div_iff₀ hy hE).mpr
    have hY : (Y - D)*E ≤ y := by
      rw [sub_mul,show D * E = max 0 (h - E/2) from div_mul_cancel₀ _ hE.ne']
      linarith only [g.floor]
    have hi : 1 ≤ A*(Y-D) := by
      unfold A
      linarith only [g.intercept,mul_le_mul_of_nonneg_right g.tilt hd,
        mul_le_mul_of_nonneg_left hd' (mul_nonneg ht hd)]
    linarith only [mul_le_mul_of_nonneg_right hi hE.le, mul_le_mul_of_nonneg_left hY hA]
  · rw [div_pow,div_pow,div_pow,← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold A N
    linarith only [g.norm,mul_le_mul_of_nonneg_right hn (mul_nonneg ht hd)]
  · rw [show loopGain (A/E) (b/E) (N/E) (1/4*(2-z)) ((1+z-2*z*D)*E) E
        ((1+z)*E + ρ*E) ((1+z)*E + E) =
        loopGain A b N (1/4*(2-z)) (1+z-2*z*D) 1 (1+z+ρ) (2+z) by
          unfold loopGain
          field_simp
          ring]
    have ho := offset z D A b N ρ hz hz' hd hd' hA hb hN
    unfold A N at ho ⊢
    linarith only [ho,g.gain,mul_le_mul_of_nonneg_right g.loss hd,mul_nonneg ht (sq_nonneg D)]

/-- Three rational certificates cover the measured fraction interval. -/
theorem cover (E R y r h : ℝ) (hh : 0 ≤ h) (hE : 0 < E) (hR : 35 * E ≤ R)
    (hl : 1 / 5 * R ≤ y + h) (hu : y + h ≤ 3 / 10 * R) (hr : R ≤ r + y + h + E) :
    ∃ ρ Y a b n t, Band E R y r h ρ Y a b n t := by
  have h₁ : h - E/2 ≤ max 0 (h - E/2) := le_max_right _ _
  rcases le_total (y+h) (0.206*R) with hu₁|hl₁
  · refine ⟨0.235,6.5,0.15385,0.03734,0.1584,0.026,?_⟩
    constructor <;> norm_num <;> linarith
  rcases le_total (y+h) (0.22*R) with h'|h'
  · refine ⟨0.25,6.71,0.1491,0.0381,0.154,0.025,?_⟩
    constructor <;> norm_num <;> linarith
  refine ⟨0.33,7.2,0.139,0.0426,0.1455,0.021,?_⟩
  constructor <;> norm_num <;> linarith

end LeanTheory.CRN.Design.Sensor.Share
