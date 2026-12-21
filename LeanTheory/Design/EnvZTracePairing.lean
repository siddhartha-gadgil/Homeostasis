/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPairing
public import LeanTheory.Design.EnvZOccupation

/-! # Uniform boundary control for scalar tracking on a finite window -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory Filter Set
open scoped Topology

/-- A single comparison primitive controls every smoothing scale. -/
theorem primitive_increment (U T F D : ℝ → ℝ) (M : ℝ)
    (hu : ∀ x, HasDerivAt U (|F x| * M) x) (ht : ∀ x, HasDerivAt T (F x * D x) x)
    (hd : ∀ x, |D x| ≤ M) (a b : ℝ) :
    |T b - T a| ≤ |U b - U a| := by
  have h (x : ℝ) : |F x * D x| ≤ |F x| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd x) (abs_nonneg _)
  have hp : Monotone (fun x => U x + T x) := by
    apply monotone_of_deriv_nonneg (fun x => ((hu x).add (ht x)).differentiableAt)
    intro x
    rw [((hu x).add (ht x)).deriv]
    linarith [(abs_le.mp (h x)).1]
  have hn : Monotone (fun x => U x - T x) := by
    apply monotone_of_deriv_nonneg (fun x => ((hu x).sub (ht x)).differentiableAt)
    intro x
    rw [((hu x).sub (ht x)).deriv]
    exact sub_nonneg.mpr (abs_le.mp (h x)).2
  have le (x y : ℝ) (hxy : x ≤ y) : |T y - T x| ≤ |U y - U x| := by
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [hp hxy, hn hxy]
  rcases le_total a b with hab | hba
  · exact le a b hab
  · rw [abs_sub_comm, abs_sub_comm (U b)]
    exact le b a hba

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- Uniform trace bound for all smoothed tracking functions on a compact set. -/
theorem tracking_trace (f x : Y → ℝ) (F G : ℝ → ℝ) (M : ℝ)
    (hf : Continuous f) (hx : Continuous x) (hF : Continuous F) (hG : Continuous G) :
    ∃ B : ℝ, ∀ H D T : ℝ → ℝ, (∀ s, |G s - H s| ≤ M) → (∀ s, |D s| ≤ M) →
      (∀ s, HasDerivAt T (F s * D s) s) → ∀ a b : Y,
      |(f b * H (x b) - T (x b)) - (f a * H (x a) - T (x a))| ≤ B := by
  obtain ⟨U,hU,hu⟩ := antiderivative (fun s => |F s| * M) (by fun_prop)
  let P := fun z => |f z| * (|G (x z)| + M) + |U (x z)|
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_univ.image hc).bddAbove
  refine ⟨B + B, ?_⟩
  intro H D T hh hd ht a b
  have h (z : Y) : |f z * H (x z)| + |U (x z)| ≤ B := by
    refine le_trans ?_ (show P z ≤ B from hB ⟨z, mem_univ _, rfl⟩)
    rw [abs_mul]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [abs_sub_comm (H (x z)), add_comm] using
      (abs_sub_le (H (x z)) (G (x z)) 0).trans (add_le_add (by
        rw [abs_sub_comm]; exact hh _) le_rfl)
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have hm := (primitive_increment U T F D M hu ht hd (x a) (x b)).trans (abs_sub _ _)
  linarith only [h a, h b, hm, abs_sub (f b * H (x b)) (f a * H (x a))]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Pairing estimate with one trace bound for every observation window. -/
theorem tracked_window
    (x f g dx df e r : Y → ℝ) (L M : ℝ) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hx : Continuous x) (hf : Continuous f) (hg : Continuous g)
    (hdx : Continuous dx) (hdf : Continuous df) (he : Continuous e) (hr : Continuous r)
    (ht : Tracks x f L e) (hu : Tracks x g M r) :
    ∃ B : ℝ, ∀ (γ : C(ℝ, Y)) (a b : ℝ), a ≤ b →
    (∀ t ∈ Ioo a b, HasDerivAt (fun s => x (γ s)) (dx (γ t)) t) →
    (∀ t ∈ Ioo a b, HasDerivAt (fun s => f (γ s)) (df (γ t)) t) →
    let ν := occupation γ a b
    |∫ z, df z * g z ∂ν| ≤ (∫ z, |df z| * r z + e z * M * |dx z| ∂ν) + B := by
  obtain ⟨F, hF, hfe⟩ := ht
  obtain ⟨G, hG, hgr⟩ := hu
  have hfc := continuous_of_slope F L hl hF
  obtain ⟨B,hB⟩ := tracking_trace f x F G M hf hx hfc (continuous_of_slope G M hm hG)
  refine ⟨B, ?_⟩
  intro γ a b hab hx' hf' ν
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
  apply ge_of_tendsto (lim.add_const B)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδ1
  obtain ⟨H, D, hH, hD, hH', hDM, hGH⟩ := smooth_scalar G M δ hm hδ hG
  obtain ⟨T, hT, hT'⟩ := antiderivative (fun s => F s * D s) (hfc.mul hD)
  let V := fun z => df z * H (x z) + (f z - F (x z)) * D (x z) * dx z
  have hv : Continuous V := by unfold V; fun_prop
  have hz : |∫ z, V z ∂ν| ≤ B := by
    rw [occupation_derivative γ a b hab (fun z => f z * H (x z) - T (x z)) V
      (by fun_prop) hv]
    · exact hB H D T (fun s => (hGH s).trans (mul_le_of_le_one_right hm hδ1.le))
        hDM hT' (γ a) (γ b)
    intro t ht
    have h₁ := (hH' _).comp t (hx' t ht)
    have h₂ := (hT' _).comp t (hx' t ht)
    convert ((hf' t ht).mul h₁).sub h₂ using 1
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
  refine le_trans (b := |(∫ z, df z * g z ∂ν) - ∫ z, V z ∂ν| + |∫ z, V z ∂ν|) ?_
    (add_le_add ?_ hz)
  · simpa using abs_sub_le (∫ z, df z * g z ∂ν) (∫ z, V z ∂ν) 0
  rw [← integral_sub (hi (fun z => df z * g z) (by fun_prop)) (hi V hv), ← integral_mul_const,
    ← integral_add hiP (hiQ.mul_const δ)]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (hi _ (by fun_prop)) (hiP.add (hiQ.mul_const δ)) hbound)

end LeanTheory.CRN.Design.Phase
