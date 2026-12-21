/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZStationary
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Invariant logarithmic identity for the EnvZ removal reaction
See equation (5) of note 180. A single primitive combines the integrations by parts.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] (φ : C(ℝ × X, X))

/-- A continuous time derivative of a continuous observable has zero invariant mean. -/
theorem mean_derivative (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z t, HasDerivAt (fun s => f (φ (s, z))) (g (φ (t, z))) t) :
    (∫ z, g z ∂ν) = 0 := by
  let F : C(X, ℂ) := ⟨fun z => ↑(f z), by fun_prop⟩
  let G : C(X, ℂ) := ⟨fun z => ↑(g z), by fun_prop⟩
  let T : ℝ → Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    fun t => Lp.compMeasurePreservingₗᵢ ℂ _ (hp t)
  let A := ContinuousMap.toLp 2 ν ℂ (E := ℂ)
  have h₁ := translate_derivative ν φ h₀ hp 1 0 (fun _ t => hasDerivAt_const t (1 : ℂ))
  have h₂ := translate_derivative ν φ h₀ hp F G (fun z t => (hd z t).ofReal_comp)
  have hh := h₁.inner ℂ h₂
  change HasDerivAt (fun t => ⟪T t (A 1), T t (A F)⟫_ℂ)
    (⟪T 0 (A 1), A G⟫_ℂ + ⟪A 0, T 0 (A F)⟫_ℂ) 0 at hh
  have he : T 0 (A 1) = A 1 := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (A 1) (hp 0)).trans
      (Filter.Eventually.of_forall fun x => by simp [h₀])
  simp only [LinearIsometry.inner_map_map, he, map_zero, inner_zero_left, add_zero] at hh
  have hz := congrArg Complex.re (hh.unique (hasDerivAt_const _ _))
  rw [pairing_integral] at hz
  simpa [G] using hz


/-- The primitive combines the terms containing a and log a. -/
def primitive (A k C a d j : ℝ) : ℝ :=
  A * (a * d - a ^ 2 / 2 - C * a / k + j * Real.log a / k)

/-- Derivative of the primitive using the removal balance. -/
theorem primitive_derivative (A k C : ℝ) (hk : k ≠ 0)
    (a d j : ℝ → ℝ) (t da dd dj : ℝ)
    (ha : HasDerivAt a da t) (hd : HasDerivAt d dd t) (hj : HasDerivAt j dj t)
    (hn : a t ≠ 0) (he : da = j t - C * a t - k * a t * (a t - d t)) :
    HasDerivAt (fun s => primitive A k C (a s) (d s) (j s))
      (A * a t * dd + dj * (A / k * Real.log (a t)) + A * da ^ 2 / (k * a t)) t := by
  have hh := (((((ha.mul hd).sub ((ha.pow 2).div_const 2)).sub
    ((ha.const_mul C).div_const k)).add ((hj.mul (ha.log hn)).div_const k)).const_mul A)
  convert hh using 1
  · rfl
  rw [he]
  field_simp
  ring

/-- Invariant identity (5), with b = B z − m X and C = A + m + N + O.
The release and capture speeds can differ arbitrarily. -/
theorem log_balance (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (A k C : ℝ) (hk : k ≠ 0) (a d j da dd dj b : X → ℝ)
    (ha : Continuous a) (hd : Continuous d) (hj : Continuous j)
    (hda : Continuous da) (hdd : Continuous dd) (hdj : Continuous dj) (hb : Continuous b)
    (hn : ∀ z, a z ≠ 0) (he : ∀ z, da z = j z - C * a z - k * a z * (a z - d z))
    (ha' : ∀ z t, HasDerivAt (fun s => a (φ (s, z))) (da (φ (t, z))) t)
    (hd' : ∀ z t, HasDerivAt (fun s => d (φ (s, z))) (dd (φ (t, z))) t)
    (hj' : ∀ z t, HasDerivAt (fun s => j (φ (s, z))) (dj (φ (t, z))) t) :
    (∫ z, (b z - A * a z) * dd z ∂ν) =
      ∫ z, b z * dd z + dj z * (A / k * Real.log (a z)) + A * da z ^ 2 / (k * a z) ∂ν := by
  let G := fun z => A * a z * dd z + dj z * (A / k * Real.log (a z)) +
    A * da z ^ 2 / (k * a z)
  have hg : Continuous G := by
    unfold G
    fun_prop (disch := exact fun z => mul_ne_zero hk (hn z))
  have hh := mean_derivative ν φ h₀ hp (fun z => primitive A k C (a z) (d z) (j z)) G
    (by unfold primitive; fun_prop (disch := exact hn _)) hg
    (fun z t => primitive_derivative A k C hk _ _ _ t _ _ _ (ha' z t) (hd' z t)
      (hj' z t) (hn _) (he _))
  have hi : Integrable (fun z => (b z - A * a z) * dd z) ν :=
    (show Continuous (fun z => (b z - A * a z) * dd z) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← add_zero (∫ z, (b z - A * a z) * dd z ∂ν), ← hh,
    ← integral_add hi (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with z
  unfold G
  ring

/-- Equation (5) for the eight-species velocity. Only nonvanishing ADP-bound
EnvZ and nonzero removal association are needed beyond the measured dynamics. -/
theorem removal_identity (h₀ : ∀ z, φ (0, z) = z)
    (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(X, Fin 8 → ℝ))
    (hk : k 8 ≠ 0) (hn : ∀ z, y z 0 ≠ 0)
    (hdy : ∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (velocity k m E R (y (φ (t, z))) i) t) :
    let v := fun z => velocity k m E R (y z)
    let x := fun z => v z 0 + v z 7
    let b := fun z => k 1 * y z 1 - m * (y z 0 + y z 7)
    let dj := fun z => k 1 * v z 1 + (k 9 + k 10) * x z
    (∫ z, x z * (v z 0 - v z 6) ∂ν) =
      ∫ z, b z * (v z 0 - v z 6) + dj z * (k 0 / k 8 * Real.log (y z 0)) +
        k 0 * (v z 0) ^ 2 / (k 8 * y z 0) ∂ν := by
  intro v x b dj
  let j := fun z => k 1 * y z 1 + (k 9 + k 10) * (y z 0 + y z 7)
  have hv (i : Fin 8) : Continuous (fun z => v z i) := by
    fin_cases i <;> simp only [v, velocity, envz_field, Fin.isValue] <;> fun_prop
  have hh := log_balance ν φ h₀ hp (k 0) (k 8) (k 0 + m + (k 9 + k 10)) hk
    (fun z => y z 0) (fun z => y z 0 - y z 6) j (fun z => v z 0) (fun z => v z 0 - v z 6)
    dj b (by fun_prop) (by fun_prop) (by unfold j; fun_prop) (hv 0) ((hv 0).sub (hv 6))
    (by unfold dj x; fun_prop) (by unfold b; fun_prop) hn
    (by intro z; simp [v, velocity, envz_field, j]; ring)
    (fun z t => hdy z t 0) (fun z t => (hdy z t 0).sub (hdy z t 6))
    (fun z t => ((hdy z t 1).const_mul (k 1)).add
      (((hdy z t 0).add (hdy z t 7)).const_mul (k 9 + k 10)))
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (· * (v z 0 - v z 6))
  simp [x, b, v, velocity, envz_field]
  ring

/-- The capped logarithm in the final nonlinear estimate. -/
def capped (A k M a : ℝ) : ℝ := A / k * Real.log (min a (M / A))

/-- One-sided finite difference estimate. The two source terms j and l
may differ. No differentiation at the cap is required. -/
theorem capped_le (A k M a b j l : ℝ) (hA : 0 < A) (hk : 0 < k)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    l * (capped A k M a - capped A k M b) ≤
      M * |(a - j / (k * a)) - (b - l / (k * b))| + A / k * |j - l| := by
  let c := min a (M / A)
  have hc : 0 < c := lt_min ha (by positivity)
  have hca : c ≤ a := min_le_left _ _
  have hcm : A * c ≤ M := by
    rw [mul_comm, ← le_div_iff₀ hA]
    exact min_le_right _ _
  rcases le_total c b with h | h
  · have hlog : capped A k M a ≤ capped A k M b := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.log_le_log hc (le_min h (min_le_right _ _))
    exact (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr hlog)).trans (by positivity)
  have hb' : min b (M / A) = b := min_eq_left (h.trans (min_le_right _ _))
  have hab := h.trans hca
  have hlog := Real.log_le_sub_one_of_pos (div_pos hc hb)
  rw [Real.log_div hc.ne' hb.ne'] at hlog
  let Δ := (a - j / (k * a)) - (b - l / (k * b))
  have hfrac : l * (A / k * (c / b - 1)) ≤ A * c * (Δ + (j - l) / (k * a)) := by
    have eq : A * c * (Δ + (j - l) / (k * a)) - l * (A / k * (c / b - 1)) =
        A * c * (a - b) + A * l * (a - c) / (k * a) := by
      unfold Δ
      field_simp
      ring
    rw [← sub_nonneg, eq]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
      (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hca)) (by positivity))
  have hsrc : A * c * ((j - l) / (k * a)) ≤ A / k * |j - l| := by
    calc
      _ ≤ A * a * (|j - l| / (k * a)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
          (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca hA.le) (by positivity))
      _ = _ := by field_simp
  unfold capped
  rw [hb', ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog
    (div_pos hA hk).le) hl.le).trans (hfrac.trans ?_)
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self Δ) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hcm (abs_nonneg _))) hsrc

/-- Global two-variable Lipschitz bound for a positive lower source bound L. -/
theorem capped_lipschitz (A k M a b j l L : ℝ) (hA : 0 < A) (hk : 0 < k)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hj : L ≤ j) (hl : L ≤ l) :
    |capped A k M a - capped A k M b| ≤
      M / L * |(a - j / (k * a)) - (b - l / (k * b))| + A / (k * L) * |j - l| := by
  have h₁ := capped_le A k M a b j l hA hk hM ha hb (hL.trans_le hl)
  have h₂ := capped_le A k M b a l j hA hk hM hb ha (hL.trans_le hj)
  rw [abs_sub_comm l j, abs_sub_comm (b - l / (k * b))] at h₂
  rw [div_mul_eq_mul_div, show A / (k * L) = A / k / L by ring, div_mul_eq_mul_div (A / k),
    ← add_div, le_div_iff₀ hL, mul_comm]
  rcases le_total (capped A k M b) (capped A k M a) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)).trans h₁
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h)).trans h₂

/-- At cap M = BE the discarded logarithmic tail contributes with the favorable sign. -/
theorem capped_sign (A k B E z m X a : ℝ) (hA : 0 < A) (hk : 0 < k) (hB : 0 < B)
    (hE : 0 < E) (hz : z ≤ E) (hm : 0 ≤ m) (hx : 0 ≤ X) :
    (B * z - m * X - A * a) * (A / k * Real.log a) ≤
      (B * z - m * X - A * a) * capped A k (B * E) a := by
  unfold capped
  rcases le_total a (B * E / A) with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have hh : B * z - m * X - A * a ≤ 0 := by
    linarith [mul_nonneg hm hx, mul_le_mul_of_nonneg_left hz hB.le, (div_le_iff₀ hA).mp h]
  exact mul_le_mul_of_nonpos_left
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) (div_pos hA hk).le) hh

end LeanTheory.CRN.Design.Phase
