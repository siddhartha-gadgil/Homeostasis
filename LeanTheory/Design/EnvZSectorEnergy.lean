/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZExcursion

/-! # Sector estimate for removal with a time-dependent amount of free sensor -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor.SectorEnergy

open MeasureTheory

/-- A pointwise dissipation inequality. No bound on the rate of change
of the binding coefficient a is needed. -/
theorem dissipate (m u v D j a W L Z : ℝ)
    (hm : 0 ≤ m) (hu : 0 < u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hd : a ≤ D)
    (hj : D * v ^ 2 ≤ 2 * (m + v) * u * j ^ 2) :
    u * (a * (W + L)) ^ 2 ≤ u * D ^ 2 * L ^ 2 + u * j ^ 2 * Z ^ 2 -
      D * (2 * W * (-(m + v) * W - u * (a * (W + L)) - v * Z)) := by
  have hD := ha.trans hd
  have h : 0 ≤ 2 * (m + v) * D * W ^ 2 + 2 * D * v * W * Z + u * j ^ 2 * Z ^ 2 := by
    rcases (add_nonneg hm hv).eq_or_lt with hh|hh
    · have : v = 0 := by linarith
      rw [this]
      linarith only [mul_nonneg (mul_nonneg hm hD) (sq_nonneg W),
        mul_nonneg (mul_nonneg hu.le (sq_nonneg j)) (sq_nonneg Z)]
    apply nonneg_of_mul_nonneg_right _ hh
    linarith only [mul_nonneg hD (sq_nonneg (2 * (m + v) * W + v * Z)),
      mul_le_mul_of_nonneg_right hj (sq_nonneg Z)]
  have hd' := sub_nonneg.mpr hd
  linarith only [h,mul_nonneg (mul_nonneg (mul_nonneg hu.le ha) hd') (sq_nonneg (W + L)),
    mul_nonneg (mul_nonneg (mul_nonneg hu.le hD) hd') (sq_nonneg L),
    mul_nonneg (mul_nonneg (mul_nonneg hu.le hD) ha) (sq_nonneg W)]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A scalar dissipation inequality with adjustable storage weight. -/
def Certificate (m u v D j w s : ℝ) : Prop :=
  ∀ a W L Z : ℝ, 0 ≤ a → a ≤ D →
    w * (a * (W + L)) ^ 2 ≤ w * D ^ 2 * (1 + 4 * s) * L ^ 2 + w * j ^ 2 * Z ^ 2 -
      D * (2 * W * (-(m + v) * W - u * (a * (W + L)) - v * Z))

theorem window (γ : C(ℝ, Y)) (s t : ℝ) (hst : s ≤ t)
    (W L Z I : C(Y, ℝ)) (m u v D j w δ : ℝ)
    (hw : 0 < w) (hD : 0 ≤ D) (hj : Certificate m u v D j w δ)
    (hi : ∀ z, ∃ a : ℝ, 0 ≤ a ∧ a ≤ D ∧ I z = a * (W z + L z))
    (he : ∀ r ∈ Set.Ioo s t, HasDerivAt (fun b => W (γ b))
      (-(m + v) * W (γ r) - u * I (γ r) - v * Z (γ r)) r) :
    let ν := Phase.occupation γ s t
    size ν I ^ 2 ≤ D ^ 2 * (1 + 4 * δ) * size ν L ^ 2 + j ^ 2 * size ν Z ^ 2 +
      D / w * W (γ s) ^ 2 := by
  intro ν
  let G := fun z => -(m + v) * W z - u * I z - v * Z z
  let P := fun z => 2 * W z * G z
  have hp := Phase.occupation_derivative γ s t hst (fun z => W z ^ 2) P
    (by fun_prop) (by unfold P G; fun_prop) (by
      intro r hr
      convert (he r hr).pow 2 using 1
      simp [P,G])
  have h (z) : w * I z ^ 2 ≤ w * D ^ 2 * (1 + 4 * δ) * L z ^ 2 + w * j ^ 2 * Z z ^ 2 - D * P z := by
    obtain ⟨a,ha,hd,eq⟩ := hi z
    unfold P G
    rw [eq]
    exact hj a _ _ _ ha hd
  have it (f : Y → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn := integral_mono (μ := ν) (it _ (by fun_prop))
    (it _ (by unfold P G; fun_prop)) h
  rw [integral_sub (it _ (by fun_prop)) (it _ (by unfold P G; fun_prop)),
    integral_add (it _ (by fun_prop)) (it _ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at hn
  rw [size_sq,size_sq,size_sq]
  apply le_of_mul_le_mul_left _ hw
  rw [mul_add,← mul_assoc w (D / w),mul_div_cancel₀ _ hw.ne']
  change (∫ z, P z ∂ν) = _ at hp
  rw [hp] at hn
  linarith only [hn,mul_nonneg hD (sq_nonneg (W (γ t)))]


theorem root (I D j L Z W w δ B E T q : ℝ)
    (hw : 0 < w) (hδ : 0 ≤ δ) (hd : 0 ≤ D) (ht : 0 ≤ T) (hq : 0 ≤ q)
    (hl : 0 ≤ L) (hz : 0 ≤ Z)
    (hL : L ≤ B * T / 2) (hZ : Z ≤ 3 * (B + E) * T / 2)
    (h : I ^ 2 ≤ D ^ 2 * (1 + 4 * δ) * L ^ 2 + j ^ 2 * Z ^ 2 + D / w * W ^ 2)
    (hb : (D * B / 2) ^ 2 * (1 + 4 * δ) + (j * (3 * (B + E) / 2)) ^ 2 ≤ q ^ 2) :
    I ≤ q * T + Real.sqrt (D / w) * |W| := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : (Real.sqrt (D / w) * |W|) ^ 2 = D / w * W ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg hd hw.le),sq_abs]
  linarith only [h,he,mul_le_mul_of_nonneg_right hb (sq_nonneg T),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hL 2) (show 0 ≤ D^2*(1+4 * δ) by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hZ 2) (sq_nonneg j),
    mul_nonneg (mul_nonneg hq ht) (show 0 ≤ Real.sqrt (D / w) * |W| by positivity)]

theorem triangle (ν : Measure Y) [IsFiniteMeasure ν] (f g : C(Y, ℝ)) :
    size ν (f + g) ≤ size ν f + size ν g := by
  unfold size
  rw [map_add]
  exact norm_add_le _ _

end LeanTheory.CRN.Design.Sensor.SectorEnergy
