/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Stability.SharedInput
public import LeanTheory.Design.EnvZSensorWindow

/-! # Time-domain feedback on the two free regulator inputs -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open MeasureTheory
open scoped RealInnerProductSpace

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The L² seminorm of a continuous real observable. -/
def size (ν : Measure Y) [IsFiniteMeasure ν] (f : C(Y, ℝ)) :=
  ‖ContinuousMap.toLp 2 ν ℝ f‖

theorem size_sq (ν : Measure Y) [IsFiniteMeasure ν] (f : C(Y, ℝ)) :
    size ν f ^ 2 = ∫ z, f z ^ 2 ∂ν := by
  rw [size,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f] with z hz
  rw [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem size_path (γ : C(ℝ, Y)) (l h : ℝ) (hlh : l ≤ h) (f : C(Y, ℝ)) :
    size (Phase.occupation γ l h) f = energy l h (fun t => f (γ t)) := by
  have hs := size_sq (Phase.occupation γ l h) f
  rw [Phase.occupation_integral γ l h hlh _ (by fun_prop)] at hs
  unfold energy
  rw [← hs,Real.sqrt_sq (show 0 ≤ size _ _ from norm_nonneg _)]

/-- The scalar filter has a contractive reflection, up to the initial
stored energy. There is no dependence on the length of the interval. -/
theorem reflection (γ : C(ℝ, Y)) (l h : ℝ) (hlh : l ≤ h)
    (W G : C(Y, ℝ)) (D : ℝ) (hd : 0 < D)
    (he : ∀ t ∈ Set.Ioo l h, HasDerivAt (fun s => W (γ s))
      (-D * (W (γ t) + G (γ t))) t) :
    let ν := Phase.occupation γ l h
    size ν ((2 : ℝ) • W + G) ≤ size ν G + 2 * (‖W (γ l)‖ / Real.sqrt D) := by
  intro ν
  have hi (f : Y → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P := fun z => (((2 : ℝ) • W + G) z) ^ 2
  let Q := fun z => G z ^ 2
  have hc : Continuous P := by unfold P; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  have hp := Phase.occupation_derivative γ l h hlh (fun z => -2 * W z ^ 2)
    (fun z => D * (P z - Q z)) (by fun_prop) (by fun_prop) (by
      intro t ht
      convert ((he t ht).pow 2).const_mul (-2) using 1
      simp only [P,Q,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
      ring)
  rw [integral_const_mul,integral_sub (hi _ hc) (hi _ hq)] at hp
  have hs : D * (size ν ((2 : ℝ) • W + G) ^ 2 - size ν G ^ 2) ≤ 2 * ‖W (γ l)‖ ^ 2 := by
    rw [size_sq,size_sq]
    change D * ((∫ z, P z ∂ν) - ∫ z, Q z ∂ν) ≤ _
    rw [hp]
    have hh : ‖W (γ l)‖ ^ 2 = W (γ l) ^ 2 := by rw [Real.norm_eq_abs,sq_abs]
    linarith only [hh,sq_nonneg (W (γ h))]
  have ht : 0 ≤ size ν G := norm_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  have hB : D * (‖W (γ l)‖ / Real.sqrt D) ^ 2 = ‖W (γ l)‖ ^ 2 := by
    rw [div_pow,Real.sq_sqrt hd.le,mul_div_cancel₀ _ hd.ne']
  apply le_of_mul_le_mul_left _ hd
  linarith only [hs,hB,sq_nonneg ‖W (γ l)‖,
    show 0 ≤ D * size ν G * (‖W (γ l)‖ / Real.sqrt D) by positivity]


/-- The common-input bound of the measured-pool argument for any finite
observation window. Here A and P are the two multiplicative errors. -/
theorem feedback_window (γ : C(ℝ, Y)) (l h : ℝ) (hlh : l ≤ h)
    (W L M A P : C(Y, ℝ)) (D u v j a b N : ℝ)
    (hd : 0 < D) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1) (hj : v ≤ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (he : ∀ t ∈ Set.Ioo l h, HasDerivAt (fun s => W (γ s))
      (-D * (W (γ t) + (u * (L (γ t) + A (γ t)) + v * (M (γ t) + P (γ t))))) t) :
    let ν := Phase.occupation γ l h
    a * size ν (W + L + A) + b * size ν (W + M + P) ≤
      a * (size ν L + j * (size ν (M - L) + size ν P)) +
      b * (size ν M + size ν P + size ν (M - L)) + N * size ν A +
      (a + b) * (‖W (γ l)‖ / Real.sqrt D) := by
  intro ν
  let T := ContinuousMap.toLp 2 ν ℝ (E := ℝ)
  have hh := reflection γ l h hlh W (u • (L+A) + v • (M+P)) D hd he
  simp only [size,map_add,map_smul] at hh
  have hbound := SharedInput.feedback (T L) (T M) (T A) (T P) (T W)
    u v j a b N (‖W (γ l)‖ / Real.sqrt D) hu hv hs hj ha hb hn hN (by positivity) hh
  simp only [size,map_add,map_sub]
  exact hbound

end LeanTheory.CRN.Design.Sensor
