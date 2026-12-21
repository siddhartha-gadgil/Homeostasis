/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTracking
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Invariant pairing estimates for observables tracking the same scalar
Smooth only one approximant by interval averages. The other is used as
the integrand in a primitive and needs only continuity.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open MeasureTheory Filter
open scoped Topology

/-- Continuous scalar functions have a global primitive. -/
theorem antiderivative (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x, HasDerivAt F (f x) x := by
  let F := fun t => ∫ s in (0 : ℝ)..t, f s
  have h (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact ⟨F, continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt), h⟩

/-- Continuity from a real slope bound. -/
theorem continuous_of_slope (f : ℝ → ℝ) (L : ℝ) (hl : 0 ≤ L)
    (h : ∀ a b, |f a - f b| ≤ L * |a - b|) : Continuous f := by
  have hh : LipschitzWith ⟨L, hl⟩ f :=
    lipschitzWith_iff_dist_le_mul.mpr (fun a b => by simpa only [Real.dist_eq] using! h a b)
  exact hh.continuous

/-- A moving average preserves the slope bound and has continuous derivative. -/
theorem smooth_scalar (f : ℝ → ℝ) (L δ : ℝ) (hl : 0 ≤ L) (hδ : 0 < δ)
    (h : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    ∃ g d : ℝ → ℝ, Continuous g ∧ Continuous d ∧ (∀ x, HasDerivAt g (d x) x) ∧
      (∀ x, |d x| ≤ L) ∧ ∀ x, |f x - g x| ≤ L * δ := by
  have hc := continuous_of_slope f L hl h
  obtain ⟨F, hF, hf⟩ := antiderivative f hc
  let g := fun x => (F (x + δ) - F x) / δ
  let d := fun x => (f (x + δ) - f x) / δ
  refine ⟨g, d, by unfold g; fun_prop, by unfold d; fun_prop, ?_, ?_, ?_⟩
  · intro x
    have he := (hf (x + δ)).comp x ((hasDerivAt_id' x).add_const δ)
    simpa only [mul_one] using! (he.sub (hf x)).div_const δ
  · intro x
    unfold d
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    simpa only [add_sub_cancel_left, abs_of_pos hδ] using h (x + δ) x
  · intro x
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F f (lt_add_of_pos_right x hδ)
      hF.continuousOn (fun y _ => hf y)
    rw [add_sub_cancel_left] at he
    change |f x - (F (x + δ) - F x) / δ| ≤ _
    rw [← he]
    exact (h x t).trans (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [ht.2], by linarith [ht.1]⟩) hl)


variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν] (φ : C(ℝ × Y, Y))

/-- Invariant integration by parts with a common scalar coordinate.
No derivative of g or of the tracking functions is assumed. -/
theorem tracked_pairing (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (x f g dx df e r : Y → ℝ) (L M : ℝ) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hx : Continuous x) (hf : Continuous f) (hg : Continuous g)
    (hdx : Continuous dx) (hdf : Continuous df) (he : Continuous e) (hr : Continuous r)
    (hx' : ∀ z t, HasDerivAt (fun s => x (φ (s, z))) (dx (φ (t, z))) t)
    (hf' : ∀ z t, HasDerivAt (fun s => f (φ (s, z))) (df (φ (t, z))) t)
    (ht : Tracks x f L e) (hu : Tracks x g M r) :
    |∫ z, df z * g z ∂ν| ≤ ∫ z, |df z| * r z + e z * M * |dx z| ∂ν := by
  obtain ⟨F, hF, hfe⟩ := ht
  obtain ⟨G, hG, hgr⟩ := hu
  have hfc := continuous_of_slope F L hl hF
  let P := fun z => |df z| * r z + e z * M * |dx z|
  let Q := fun z => |df z| * M
  have hi (a : Y → ℝ) (ha : Continuous a) : Integrable a ν :=
    ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP := hi P (by unfold P; fun_prop)
  have hiQ := hi Q (by unfold Q; fun_prop)
  have lim : Tendsto (fun δ : ℝ => (∫ z, P z ∂ν) + (∫ z, Q z ∂ν) * δ)
      (𝓝[>] 0) (𝓝 (∫ z, P z ∂ν)) := by
    have hlim : Tendsto (fun δ : ℝ => (∫ z, P z ∂ν) + (∫ z, Q z ∂ν) * δ) (𝓝[>] 0)
        (𝓝 ((∫ z, P z ∂ν) + (∫ z, Q z ∂ν) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul nhdsWithin_le_nhds)
    simpa using hlim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨H, D, hH, hD, hH', hDM, hGH⟩ := smooth_scalar G M δ hm hδ hG
  obtain ⟨T, hT, hT'⟩ := antiderivative (fun s => F s * D s) (hfc.mul hD)
  let V := fun z => df z * H (x z) + (f z - F (x z)) * D (x z) * dx z
  have hv : Continuous V := by unfold V; fun_prop
  have hz : (∫ z, V z ∂ν) = 0 := by
    apply mean_derivative ν φ h₀ hp (fun z => f z * H (x z) - T (x z)) V (by fun_prop) hv
    intro z t
    have h₁ := (hH' _).comp t (hx' z t)
    have h₂ := (hT' _).comp t (hx' z t)
    convert ((hf' z t).mul h₁).sub h₂ using 1
    · rfl
    · simp only [V, Function.comp_apply]
      ring
  have hbound (z : Y) : |df z * g z - V z| ≤ P z + Q z * δ := by
    rw [show df z * g z - V z =
      df z * (g z - H (x z)) - (f z - F (x z)) * D (x z) * dx z by unfold V; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h₁ := (abs_sub_le (g z) (G (x z)) (H (x z))).trans (add_le_add (hgr z) (hGH _))
    have h₂ := mul_le_mul (hfe z) (hDM (x z)) (abs_nonneg _) ((abs_nonneg _).trans (hfe z))
    unfold P Q
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (df z)),
      mul_le_mul_of_nonneg_right h₂ (abs_nonneg (dx z))]
  rw [← sub_zero (∫ z, df z * g z ∂ν), ← hz,
    ← integral_sub (hi (fun z => df z * g z) (by fun_prop)) (hi V hv), ← integral_mul_const,
    ← integral_add hiP (hiQ.mul_const δ)]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (hi _ (by fun_prop)) (hiP.add (hiQ.mul_const δ)) hbound)

/-- Bound the pairing by one shared pointwise majorant P. -/
theorem pairing_bound (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (x f g dx df P : Y → ℝ) (L M : ℝ) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hx : Continuous x) (hf : Continuous f) (hg : Continuous g)
    (hdx : Continuous dx) (hdf : Continuous df) (hP : Continuous P)
    (hx' : ∀ z t, HasDerivAt (fun s => x (φ (s, z))) (dx (φ (t, z))) t)
    (hf' : ∀ z t, HasDerivAt (fun s => f (φ (s, z))) (df (φ (t, z))) t)
    (ht : Tracks x f L (fun z => L * P z)) (hu : Tracks x g M (fun z => M * P z))
    (h₁ : ∀ z, |dx z| ≤ P z) (h₂ : ∀ z, |df z| ≤ P z) :
    (∫ z, df z * g z ∂ν) ≤ M * (1 + L) * ∫ z, P z ^ 2 ∂ν := by
  have h := tracked_pairing ν φ h₀ hp x f g dx df _ _ L M hl hm hx hf hg hdx hdf
    (by fun_prop) (by fun_prop) hx' hf' ht hu
  refine ((le_abs_self _).trans h).trans ?_
  rw [← integral_const_mul]
  apply integral_mono
  · exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro z
  have hz := (abs_nonneg _).trans (h₁ z)
  change |df z| * (M * P z) + L * P z * M * |dx z| ≤ M * (1 + L) * P z ^ 2
  linarith only [mul_le_mul_of_nonneg_right (h₂ z) (mul_nonneg hm hz),
    mul_le_mul_of_nonneg_left (h₁ z) (mul_nonneg (mul_nonneg hl hz) hm)]

/-- Increasing the allowed pointwise error preserves a tracking estimate. -/
theorem Tracks.weaken {Z : Type*} {x f e r : Z → ℝ} {L : ℝ} (h : Tracks x f L e)
    (he : ∀ z, e z ≤ r z) :
    Tracks x f L r := by
  obtain ⟨F, hf, hh⟩ := h
  exact ⟨F, hf, fun z => (hh z).trans (he z)⟩

/-- Affine combination with the common reference coordinate. -/
theorem Tracks.affine {Z : Type*} {x f P : Z → ℝ} {L B m : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ m)
    (hP : ∀ z, 0 ≤ P z) (h : Tracks x f L (fun z => L * P z)) :
    Tracks x (fun z => B * f z - m * x z) (B * L + m) (fun z => (B * L + m) * P z) := by
  obtain ⟨F, hf, he⟩ := h
  refine ⟨fun t => B * F t - m * t, fun a b => ?_, fun z => ?_⟩
  · rw [show B * F a - m * a - (B * F b - m * b) =
        B * (F a - F b) - m * (a - b) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hm]
    linarith only [mul_le_mul_of_nonneg_left (hf a b) hb]
  · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left (he z) hb, mul_nonneg hm (hP z)]

end LeanTheory.CRN.Design.Phase
