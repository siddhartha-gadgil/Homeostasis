/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZUpper

/-! # Quantitative control of the nonlinear terms by grouped velocities

The inverse release rate r and the ratio q of release to association
remain bounded in the singular limit. The lower source bound is J.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory

/-- Coefficient bounding the weighted derivative cost. Here T is the
transfer rate and K the total exit rate from the removal complex. -/
def costFactor (B m T O K J r q : ℝ) : ℝ :=
  B + m + (T + O + m) + O ^ 2 * r / 2 + q / J * (B + K) ^ 2

/-- Pointwise estimate of the forcing by any common bound D on the
five indicated grouped velocities. -/
theorem forcing_le (A k O B m T K J j x u z c D : ℝ)
    (ha : 0 < A) (hk : 0 < k) (ho : 0 ≤ O) (hb : 0 ≤ B) (hm : 0 ≤ m)
    (ht : 0 ≤ T) (hK : 0 ≤ K) (hJ : 0 < J) (hj : J ≤ j)
    (hx : |x| ≤ D) (hu : |u| ≤ D) (hz : |z| ≤ D) (hc : |c| ≤ D) (hd : |x - u| ≤ D) :
    forcing A k O j (B * z + K * x) x u (B * z - m * x) (T * c - O * x - m * u) ≤
      costFactor B m T O K J A⁻¹ (A / k) * D ^ 2 := by
  have hD := (abs_nonneg _).trans hx
  have hj' := hJ.trans_le hj
  have aux (a b : ℝ) (h : 0 ≤ a) (h' : |b| ≤ D) : |a * b| ≤ a * D := by
    rw [abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left h' h
  have hs := (abs_sub (B * z) (m * x)).trans (add_le_add (aux _ _ hb hz) (aux _ _ hm hx))
  have hw := (abs_sub (T * c - O * x) (m * u)).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (aux _ _ ht hc) (aux _ _ ho hx))) (aux _ _ hm hu))
  have hf := (abs_add_le (B * z) (K * x)).trans (add_le_add (aux _ _ hb hz) (aux _ _ hK hx))
  have h₁ : (B * z - m * x) * (x - u) ≤ (B * D + m * D) * D := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hs hd (abs_nonneg _) ((abs_nonneg _).trans hs)
  have h₂ : -(x * (T * c - O * x - m * u)) ≤ D * (T * D + O * D + m * D) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul hx hw (abs_nonneg _) hD
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (show 0 ≤ O ^ 2 / (2 * A) by positivity)
  have h₄ := mul_le_mul (div_le_div_of_nonneg_left ha.le (mul_pos hk hJ)
    (mul_le_mul_of_nonneg_left hj hk.le)) (pow_le_pow_left₀ (abs_nonneg _) hf 2)
    (sq_nonneg _) (by positivity)
  rw [sq_abs] at h₃ h₄
  rw [show O ^ 2 / (2 * A) = O ^ 2 * A⁻¹ / 2 by ring] at h₃
  rw [show A / (k * J) = A / k / J by ring] at h₄
  unfold forcing costFactor
  rw [show O ^ 2 / (2 * A) = O ^ 2 * A⁻¹ / 2 by ring]
  linarith only [h₁, h₂, h₃, h₄]

/-- Both error terms are paid for by the same weighted logarithmic square. -/
theorem log_errors (A k a j da J α : ℝ) (ha : 0 < A) (hk : 0 < k) (hp : 0 < a)
    (hJ : 0 < J) (hj : J ≤ j) (hα : a ≤ α) :
    (da / (k * a)) ^ 2 ≤ 4 * (A⁻¹) ^ 2 * (A / k) / J * dissipationCost A k a j da ∧
    A * da ^ 2 / (k * a) ≤ 4 * α / J * dissipationCost A k a j da := by
  let W := A * j / (4 * k) * (da / a) ^ 2
  have hj' := hJ.trans_le hj
  have hw : W ≤ dissipationCost A k a j da := le_add_of_nonneg_left (by positivity)
  have hn : 0 ≤ W := by unfold W; positivity
  constructor
  · rw [show (da / (k * a)) ^ 2 = 4 * A⁻¹ ^ 2 * (A / k) / j * W by
      unfold W; field_simp]
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hJ hj) hw hn (by positivity)
  · rw [show A * da ^ 2 / (k * a) = 4 * a / j * W by unfold W; field_simp]
    have := hp.trans_le hα
    exact mul_le_mul (div_le_div₀ (by positivity) (by gcongr) hJ hj) hw hn (by positivity)


/-- The coefficient of the weighted cost after inserting the upper bound. -/
def weight (l J α r q : ℝ) : ℝ := 2 * l * (4 * r ^ 2 * q / J) + 4 * α / J

/-- Pointwise control of the enlarged majorant and the positive remainder. -/
theorem pay (A k a j da J α l D : ℝ) (ha : 0 < A) (hk : 0 < k)
    (hp : 0 < a) (hJ : 0 < J) (hj : J ≤ j) (hα : a ≤ α) (hl : 0 ≤ l) :
    l * (D + |da / (k * a)|) ^ 2 + A * da ^ 2 / (k * a) ≤
      2 * l * D ^ 2 + weight l J α A⁻¹ (A / k) * dissipationCost A k a j da := by
  obtain ⟨he, hr⟩ := log_errors A k a j da J α ha hk hp hJ hj hα
  have hs : (D + |da / (k * a)|) ^ 2 ≤ 2 * D ^ 2 + 2 * (da / (k * a)) ^ 2 := by
    linarith only [sq_nonneg (D - |da / (k * a)|), sq_abs (da / (k * a))]
  unfold weight
  linarith only [hr, mul_le_mul_of_nonneg_left hs hl, mul_le_mul_of_nonneg_left he hl]

/-- Integrated control by the squared base speed D when the weighted cost
is controlled by the forcing. -/
theorem integrated_pay {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (a j da D F : Y → ℝ) (A k J α l C : ℝ)
    (ha : 0 < A) (hk : 0 < k) (hJ : 0 < J) (hα : 0 ≤ α) (hl : 0 ≤ l)
    (hp : ∀ z, 0 < a z) (hj : ∀ z, J ≤ j z) (hu : ∀ z, a z ≤ α)
    (ca : Continuous a) (cj : Continuous j) (cda : Continuous da) (cD : Continuous D)
    (cf : Continuous F)
    (he : (∫ z, dissipationCost A k (a z) (j z) (da z) ∂ν) ≤ ∫ z, F z ∂ν)
    (hf : ∀ z, F z ≤ C * D z ^ 2) :
    l * (∫ z, (D z + |da z / (k * a z)|) ^ 2 ∂ν) + (∫ z, A * da z ^ 2 / (k * a z) ∂ν) ≤
      (2 * l + weight l J α A⁻¹ (A / k) * C) * ∫ z, D z ^ 2 ∂ν := by
  have hn : ∀ z, a z ≠ 0 := fun z => (hp z).ne'
  have hn' : ∀ z, k * a z ≠ 0 := fun z => mul_ne_zero hk.ne' (hn z)
  let W := weight l J α A⁻¹ (A / k)
  have hw : 0 ≤ W := by unfold W weight; positivity
  let T := fun z => dissipationCost A k (a z) (j z) (da z)
  have ct : Continuous T := by unfold T dissipationCost; fun_prop
  have hi (f : Y → ℝ) (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : (∫ z, T z ∂ν) ≤ C * ∫ z, D z ^ 2 ∂ν := by
    rw [← integral_const_mul]
    exact he.trans (integral_mono (hi F cf) (hi _ (by fun_prop)) hf)
  have h₂ := integral_mono (μ := ν) (hi _ (by fun_prop)) (hi _ (by fun_prop))
    (show (fun z => l * (D z + |da z / (k * a z)|) ^ 2 + A * da z ^ 2 / (k * a z)) ≤
      fun z => 2 * l * D z ^ 2 + W * T z from
      fun z => pay A k _ _ _ J α l _ ha hk (hp z) hJ (hj z) (hu z) hl)
  simp (disch := apply hi; fun_prop) only [integral_add, integral_const_mul] at h₂
  apply h₂.trans
  unfold W at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hw]

/-- Sum of five squared corrected velocities. -/
def totalSquare (f : Fin 5 → ℝ) : ℝ :=
  f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 + f 4 ^ 2

/-- Factor converting the corrected norm to a common velocity bound.
ρ denotes O/A and θ its deviation from the frozen value. -/
def scale (ρ θ : ℝ) : ℝ := 3 + |θ| + |ρ|

/-- Base speed before adding the logarithmic error. -/
def base (ρ θ : ℝ) (d : Fin 8 → ℝ) : ℝ :=
  scale ρ θ * Real.sqrt (totalSquare (group θ d))

/-- The base speed controls X', u', z', c', the difference a'−y'
and all four derivatives in the secant estimate. -/
theorem base_bounds (ρ θ : ℝ) (d : Fin 8 → ℝ) (he : envzCons d = 0) :
    let D := base ρ θ d
    let x := d 0 + d 7
    let u := d 6 + d 7
    let f := group ρ d
    |x| ≤ D ∧ |u| ≤ D ∧ |d 1| ≤ D ∧ |d 5| ≤ D ∧ |x - u| ≤ D ∧
      ‖(f 1, f 2, f 3, f 4)‖ ≤ D := by
  intro D x u f
  let v := group θ d
  let s := Real.sqrt (totalSquare v)
  have hsq : s ^ 2 = totalSquare v := Real.sq_sqrt (by unfold totalSquare; positivity)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have h (i : Fin 5) : |v i| ≤ s := by
    have hle : ∀ j : Fin 5, (v j) ^ 2 ≤ totalSquare v := by
      intro j
      have aux (a b c d e : ℝ) :
          let r := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2
          a ^ 2 ≤ r ∧ b ^ 2 ≤ r ∧ c ^ 2 ≤ r ∧ d ^ 2 ≤ r ∧ e ^ 2 ≤ r := by
        intro r
        unfold r
        have h₁ := sq_nonneg a
        have h₂ := sq_nonneg b
        have h₃ := sq_nonneg c
        have h₄ := sq_nonneg d
        have h₅ := sq_nonneg e
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨a, b, c, h₄, h₅⟩ := aux (v 0) (v 1) (v 2) (v 3) (v 4)
      fin_cases j
      · exact a
      · exact b
      · exact c
      · exact h₄
      · exact h₅
    nlinarith only [hs, hsq, hle i, sq_abs (v i), abs_nonneg (v i)]
  have hx : |x| ≤ s := h 0
  have hu : |u| ≤ s + |θ| * s := by
    rw [show u = v 4 - θ * x by change u = u + θ * x - θ * x; ring]
    refine (abs_sub _ _).trans (add_le_add (h 4) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hz : |d 1| ≤ s + s + s := by
    have hh : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun he 0
    rw [show d 1 = -(x + v 1 + v 2) by
      change d 1 = -(d 0 + d 7 + d 2 + (d 3 + d 5)); linarith, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx (h 1))) (h 2))
  have hD : D = 3 * s + |θ| * s + |ρ| * s := by
    change (3 + |θ| + |ρ|) * s = _
    ring
  have hn := mul_nonneg (abs_nonneg θ) hs
  have hm := mul_nonneg (abs_nonneg ρ) hs
  have ht : s ≤ D := by linarith
  refine ⟨hx.trans ht, hu.trans (by linarith), hz.trans (by linarith), (h 3).trans ht,
    (abs_sub _ _).trans (by linarith), ?_⟩
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  refine ⟨(h 1).trans ht, (h 2).trans ht, (h 3).trans ht, ?_⟩
  change |u + ρ * x| ≤ D
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg ρ)]

end LeanTheory.CRN.Design.Phase
