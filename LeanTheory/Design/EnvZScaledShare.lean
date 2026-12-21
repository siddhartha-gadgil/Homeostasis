/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZShareFraction

/-! # A regulator-based concentration scale for the transfer estimate -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor.ScaledShare

/-- The decrease of the centered width offsets the cost of the transfer share. -/
theorem offset (Z z D a b n ρ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ Z)
    (hl : 2 ≤ Z) (hu : Z ≤ 2.4) (hd : 0 ≤ D) (hd' : D ≤ 1 / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a ≤ n) :
    loopGain a b n (1/4*(Z-z)) (1+z-2*z*D) 1 (1+z+ρ) (2+z) ≤
      ((1+Z)/2-D)*a + (3.5+1.5*Z)*b + n*(1+Z+ρ) := by
  have h := sub_nonneg.mpr hz'
  have h₁ := mul_nonneg ha h
  have hp := hb
  have h₂ := mul_nonneg hp (mul_nonneg hz hd)
  have h₃ := mul_le_mul_of_nonneg_left (hz'.trans hu) h₁
  have h₄ := mul_le_mul_of_nonneg_left hl (mul_nonneg ha hd)
  unfold loopGain
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hn h,
    mul_nonneg ha (mul_nonneg hz hd),mul_le_mul_of_nonneg_left hd' h₁,
    mul_nonneg hp h]

/-- Test data for a range of measured phosphorylation fractions. -/
structure Band (Z E R y r h ρ Y a b n t : ℝ) : Prop where
  lower : 2 ≤ Z
  upper : Z ≤ 2.4
  pool : y + E ≤ ρ * R
  low : 0 ≤ ρ
  high : ρ ≤ 1
  floor : Y * E ≤ y + max 0 (h - E/2)
  reg : E ≤ b * r
  pos : 0 ≤ a
  slope : 0 ≤ t
  intercept : 1 ≤ a * Y
  tilt : a ≤ t * (Y - 1/2)
  order : a ≤ n
  norm : a^2 + b^2 ≤ n^2
  loss : t * (1.5*(1+Z)+ρ) ≤ a
  gain : 1.012 * ((1+Z)/2*a + (3.5+1.5*Z)*b + n*(1+Z+ρ)) < 1

theorem band_gain (Z E R y r h ρ Y a b n t z : ℝ) (hE : 0 < E) (hy : 0 < y)
    (hr : 0 < r) (hh : h ≤ E) (hz : 0 ≤ z) (hz' : z ≤ Z)
    (g : Band Z E R y r h ρ Y a b n t) :
    let D := max 0 (h - E/2) / E
    let A := a + t*D
    let N := n + t*D
    1/y ≤ A/E ∧ 1/r ≤ b/E ∧ 0 ≤ N/E ∧ (A/E)^2 + (b/E)^2 ≤ (N/E)^2 ∧
    1.012 * loopGain (A/E) (b/E) (N/E) (1/4*(Z-z)) ((1+z-2*z*D)*E) E
      ((1+z)*E + ρ*E) ((1+z)*E + E) < 1 := by
  intro D A N
  have hd : 0 ≤ D := div_nonneg (le_max_left _ _) hE.le
  have hd' : D ≤ 1/2 := (div_le_iff₀ hE).mpr (max_le (by linarith) (by linarith))
  have ht := g.slope
  have ha := g.pos
  have hn := g.order
  have hA : 0 ≤ A := add_nonneg ha (mul_nonneg ht hd)
  have hN : A ≤ N := add_le_add hn le_rfl
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left (hE.le.trans g.reg) hr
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
  · rw [show loopGain (A/E) (b/E) (N/E) (1/4*(Z-z)) ((1+z-2*z*D)*E) E
        ((1+z)*E + ρ*E) ((1+z)*E + E) =
        loopGain A b N (1/4*(Z-z)) (1+z-2*z*D) 1 (1+z+ρ) (2+z) by
          unfold loopGain
          field_simp
          ring]
    have ho := offset Z z D A b N ρ hz hz' g.lower g.upper hd hd' hA hb hN
    unfold A N at ho ⊢
    linarith only [ho,g.gain,mul_le_mul_of_nonneg_right g.loss hd,mul_nonneg ht (sq_nonneg D)]

/-- The interval 0.27 ± 0.03 permits a larger feedback budget. -/
theorem sucrose (E R y r h : ℝ) (hh : 0 ≤ h) (hE : 0 < E) (hR : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y + h) (hu : y + h ≤ 0.30 * R) (hr : R ≤ r + y + h + E) :
    ∃ ρ Y a b n t, Band 2.4 E R y r h ρ Y a b n t := by
  have h₁ : h - E/2 ≤ max 0 (h - E/2) := le_max_right _ _
  rcases le_total (y+h) (0.25*R) with hu₁|hl₁
  · refine ⟨0.279,7.9,0.12659,0.03961,0.13265,0.0172,?_⟩
    constructor <;> norm_num <;> linarith
  rcases le_total (y+h) (0.27*R) with h'|h'
  · refine ⟨0.299,8.25,0.12122,0.04082,0.12792,0.0157,?_⟩
    constructor <;> norm_num <;> linarith
  refine ⟨0.33,8.95,0.11174,0.04256,0.1196,0.0133,?_⟩
  constructor <;> norm_num <;> linarith

theorem moderate (E R y r h : ℝ) (hh : 0 ≤ h) (hE : 0 < E) (hR : 35 * E ≤ R)
    (hl : 0.20 * R ≤ y + h) (hu : y + h ≤ 0.30 * R) (hr : R ≤ r + y + h + E) :
    ∃ ρ Y a b n t, Band 2 E R y r h ρ Y a b n t := by
  obtain ⟨ρ,Y,a,b,n,t,g⟩ := Share.cover E R y r h hh hE hR (by linarith) (by linarith) hr
  refine ⟨ρ,Y,a,b,n,t,by norm_num,by norm_num,g.pool,g.low,g.high,g.floor,g.reg,g.pos,
    g.slope,g.intercept,g.tilt,g.order,g.norm,?_,?_⟩
  · linarith only [g.loss]
  linarith only [g.gain]

end LeanTheory.CRN.Design.Sensor.ScaledShare
