/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFlow
public import LeanTheory.Theory.Stability.FlowMeasure

/-! # Stationarity and strict averaged estimates on compact EnvZ flows -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open MeasureTheory
open scoped Topology

/-- The five zero signals and zero derivative of the first signal force
every species velocity to vanish on the prescribed totals. -/
theorem stationary (k : Fin 11 → ℝ) (m E R θ : ℝ) (y : Fin 8 → ℝ)
    (ha : k 0 ≠ 0) (hy : envzCons y = ![E, R])
    (h : ∀ i, group θ (velocity k m E R y) i = 0)
    (h₀ : slopes k m θ y (velocity k m E R y) 0 = 0) :
    Growth.Steady k m E R y := by
  let d := velocity k m E R y
  have htot := velocity_totals k m E R y hy
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun htot 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun htot 1
  have hx : d 0 + d 7 = 0 := h 0
  have ht : d 2 = 0 := h 1
  have hw : d 3 + d 5 = 0 := h 2
  have hc : d 5 = 0 := h 3
  have hu : d 6 + d 7 + θ * (d 0 + d 7) = 0 := h 4
  rw [hx, mul_zero, add_zero] at hu
  have hz : d 1 = 0 := by linarith
  change k 1 * d 1 - k 0 * d 0 - m * (d 0 + d 7) = 0 at h₀
  rw [hz, hx, mul_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h₀
  have hd := (mul_eq_zero.mp h₀).resolve_left ha
  intro i
  change d i = 0
  fin_cases i
  · exact hd
  · exact hz
  · exact ht
  · exact show d 3 = 0 by linarith
  · exact show d 4 = 0 by linarith
  · exact hc
  · exact show d 6 = 0 by linarith
  · exact show d 7 = 0 by linarith

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If the five corrected signals have zero energy, almost every point is stationary. -/
theorem stationary_ae (ν : Measure X) [IsFiniteMeasure ν] (φ : C(ℝ × X, X))
    (h₀ : ∀ z, φ (0, z) = z) (hp : ∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν)
    (k : Fin 11 → ℝ) (m E R θ : ℝ) (y : C(X, Fin 8 → ℝ))
    (ha : k 0 ≠ 0) (hy : ∀ z, envzCons (y z) = ![E, R])
    (hdy : ∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (velocity k m E R (y (φ (t, z))) i) t)
    (hz : ∀ i, (∫ z, (group θ (velocity k m E R (y z)) i) ^ 2 ∂ν) = 0) :
    ∀ᵐ z ∂ν, Growth.Steady k m E R (y z) := by
  let f := fun i z => group θ (velocity k m E R (y z)) i
  have hf (i : Fin 5) : Continuous (f i) := by
    simp only [f, grouped_velocity]
    fin_cases i <;> simp only [signals, Fin.isValue] <;> fun_prop
  have he (i : Fin 5) : ∀ᵐ z ∂ν, f i z = 0 := by
    have hi : Integrable (fun z => f i z ^ 2) ν :=
      ((hf i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hi).mp (hz i)
    filter_upwards [hh] with z h
    exact eq_zero_of_pow_eq_zero h
  filter_upwards [FlowMeasure.zero_paths φ ν hp f hf he] with z h
  apply stationary k m E R θ (y z) ha (hy z)
  · simpa only [f, h₀] using h 0
  have hd := signal_derivatives k m θ (fun s => y (φ (s, z))) _ 0 (hdy z 0) 0
  have eq : (fun s => signals k m θ (y (φ (s, z))) 0) = fun _ => (0 : ℝ) := by
    funext s
    rw [← grouped_velocity k m θ E R]
    exact h s 0
  rw [eq, h₀] at hd
  exact hd.unique (hasDerivAt_const _ _)


universe v

/-- A nonempty compact flow without a steady state in the coefficient
neighborhood admits an invariant probability with strictly positive input
energy and the physical pairing bound. -/
theorem strict_flow (p : Rates) (r : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) :
    ∃ N ∈ 𝓝 p, ∀ {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      [MeasurableSpace Y] [BorelSpace Y] (φ : C(ℝ × Y, Y)),
    (∀ z, φ (0, z) = z) → (∀ t s z, φ (t + s, z) = φ (t, φ (s, z))) →
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(Y, Fin 8 → ℝ)), k 0 ≠ 0 →
    (∀ z, envzCons (y z) = ![E, R]) → (∀ z, coefficients k m (y z) ∈ N) →
    (∀ z, ¬ Growth.Steady k m E R (y z)) →
    let d := fun z => velocity k m E R (y z)
    (∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (d (φ (t, z)) i) t) →
    let x := fun z => d z 0 + d z 7
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧
      (∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν) ∧
      0 < (∫ z, x z ^ 2 ∂ν) ∧
      (∫ z, x z ^ 2 ∂ν) / 8 ≤ ∫ z, x z * (d z 0 - d z 6) ∂ν := by
  obtain ⟨N, hn, B, _, h⟩ := flow_estimate.{v} p r hc hd hf hg hv hu hj ho hr hρ hb hm
  refine ⟨N, hn, ?_⟩
  intro Y _ _ _ _ _ φ h₀ hadd k m E R y ha hy hk hne d hdy x
  obtain ⟨ν, hν, hp⟩ := FlowMeasure.invariant_probability φ h₀ hadd
  obtain ⟨hpair, hsum⟩ := h ν φ h₀ hp k m E R y ha hy hk hdy
  refine ⟨ν, hν, hp, ?_, hpair⟩
  let θ := k 10 / k 0 - p 8
  let S := fun i => ∫ z, group θ (d z) i ^ 2 ∂ν
  have hs (i : Fin 5) : 0 ≤ S i := integral_nonneg (fun z => sq_nonneg _)
  change S 0 + S 1 + S 2 + S 3 + S 4 ≤ B * S 0 at hsum
  change 0 < S 0
  by_contra! hneg
  have hz := le_antisymm hneg (hs 0)
  rw [hz, mul_zero] at hsum
  have hzero (i : Fin 5) : S i = 0 := by
    exact le_antisymm (by
      have h₁ : S 1 ≤ 0 := by linarith [hs 2, hs 3, hs 4]
      have h₂ : S 2 ≤ 0 := by linarith [hs 1, hs 3, hs 4]
      have h₃ : S 3 ≤ 0 := by linarith [hs 1, hs 2, hs 4]
      have h₄ : S 4 ≤ 0 := by linarith [hs 1, hs 2, hs 3]
      fin_cases i
      · exact hneg
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄) (hs i)
  obtain ⟨z, hsteady⟩ := (stationary_ae ν φ h₀ hp k m E R θ y ha hy hdy hzero).exists
  exact hne z hsteady

end LeanTheory.CRN.Design.Phase
