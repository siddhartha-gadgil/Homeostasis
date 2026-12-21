/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSectorEnergy

/-! # Combining dilution and catalysis in one energy inequality -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor.SectorEnergy

/-- A relative transfer bound suffices even at arbitrarily slow removal. -/
theorem joint (m u v s : ℝ) (hm : 0 < m) (hu : 0 < u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (h₁ : v ≤ m / 4) (h₂ : v ≤ s * (m + u)) :
    ∃ w : ℝ, 0 < w ∧ Certificate m u v 2 (Real.sqrt (s * (1 + 4 * s))) w s := by
  let d := 2 * s * m / (1 + 4 * s)
  have hd : 0 ≤ d := by unfold d; positivity
  have he : d * (1 + 4 * s) = 2 * s * m := div_mul_cancel₀ _ (by positivity)
  have hcross : 2 * v^2 ≤ m * (u + d) * (s * (1 + 4 * s)) := by
    have h : v^2 ≤ (s*m)^2 + 2*s*u*v := by
      linarith only [sq_nonneg (v-s*m),mul_le_mul_of_nonneg_right h₂ hv]
    linarith only [h,congrArg (fun z => z * (m*s)) he,
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hs hu.le),
      mul_nonneg (mul_nonneg hm.le hu.le) (sq_nonneg s)]
  refine ⟨u+d,by positivity,?_⟩
  intro a W L Z ha ha'
  rw [Real.sq_sqrt (by positivity)]
  have hz : 0 ≤ 2*m*W^2 + 4*v*W*Z + (u+d)*(s*(1+4*s))*Z^2 := by
    apply nonneg_of_mul_nonneg_right _ hm
    linarith only [sq_nonneg (m*W+v*Z),mul_le_mul_of_nonneg_right hcross (sq_nonneg Z)]
  have h₀ := dissipate 0 u 0 2 0 a W L Z le_rfl hu le_rfl ha ha' (by norm_num)
  have hb : d * (a * (W+L))^2 ≤ d * 2^2 * (1+4*s)*L^2 + 2*m*W^2 := by
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha ha' 2)
      (show 0 ≤ d * (W+L)^2 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1+4*s by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+4*s by positivity),
      congrArg (fun z => z * (W+L)^2) he, mul_nonneg hm.le (sq_nonneg (W-4*s*L)),
      congrArg (fun z => z * ((1+4*s)*L^2)) he]
  linarith only [hz,h₀,hb,mul_nonneg hv (sq_nonneg W),
    mul_nonneg (mul_nonneg hu.le hs) (sq_nonneg L)]

theorem cost (B E s : ℝ) (hE : 0 < E) (hs : 0 ≤ s) (lo : 2 * E ≤ B)
    (hi : B ≤ 3 * E) :
    (2 * B / 2)^2 * (1 + 4 * s) +
      (Real.sqrt (s * (1 + 4 * s)) * (3 * (B + E) / 2))^2 ≤ (B + 12*s*E)^2 := by
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  have h : 4 * B^2 + 9/4 * (B+E)^2 ≤ 24 * B * E := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ 25*B - 3*E by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ B+E by linarith) (show B+E ≤ 4*E by linarith) 2)
    (sq_nonneg s)]

end LeanTheory.CRN.Design.Sensor.SectorEnergy
