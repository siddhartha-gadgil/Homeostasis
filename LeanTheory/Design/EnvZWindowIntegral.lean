/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZInvariant
public import LeanTheory.Design.EnvZWindow

/-! # Integrated phase bound with boundary costs -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped InnerProductSpace
open MeasureTheory

universe v

/-- Coercivity survives pointwise errors with the same endpoint charges. -/
theorem window_bound (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ η ε M : ℝ, 0 < η ∧ 0 < ε ∧ 0 < M ∧
    ∀ {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (ν : Measure Y) [IsFiniteMeasure ν] (f q : Fin 5 → C(Y, ℂ))
      (l h : Fin 5 → ℂ) (θ : ℝ), -(1 / 8) ≤ θ →
    let A := ContinuousMap.toLp 2 ν ℂ (E := ℂ)
    (∀ i j, ⟪A (q i), A (f j)⟫_ℂ + ⟪A (f i), A (q j)⟫_ℂ =
      ⟪h i, h j⟫_ℂ - ⟪l i, l j⟫_ℂ) →
    let x := f 0
    let t := f 1
    let w := f 2
    let c := f 3
    let u := f 4
    let a := q 1 + (((C : ℂ) + D + F) • t + (C : ℂ) • (x + w))
    let b := q 2 - ((F : ℂ) • t - (J : ℂ) • c)
    let d := q 3 + (((g : ℂ) + v + U + J) • c - (g : ℂ) • w + (v : ℂ) • u)
    let e := q 4 + ((O : ℂ) * r) • q 0 - ((J : ℂ) • c - (O : ℂ) • x)
    (∀ z, ‖a z‖ ^ 2 + ‖b z‖ ^ 2 + ‖d z‖ ^ 2 + ‖e z‖ ^ 2 ≤
      η * (‖x z‖ ^ 2 + ‖t z‖ ^ 2 + ‖w z‖ ^ 2 + ‖c z‖ ^ 2 + ‖u z‖ ^ 2)) →
    ε * ((∫ z, ‖x z‖ ^ 2 ∂ν) + (∫ z, ‖t z‖ ^ 2 ∂ν) + (∫ z, ‖w z‖ ^ 2 ∂ν) +
      (∫ z, ‖c z‖ ^ 2 ∂ν) + (∫ z, ‖u z‖ ^ 2 ∂ν)) + (∫ z, ‖x z‖ ^ 2 ∂ν) / 8 ≤
    (∫ z, (⟪x z, x z - (u z - (θ : ℂ) • x z)⟫_ℂ).re ∂ν) +
      margin C D F g v U J O r (2 * ε) M l (fun i => l i / 2) +
      margin C D F g v U J O r (2 * ε) M h (fun i => -h i / 2) := by
  obtain ⟨ε,M,he,hm,H⟩ := window_margin.{v} C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨ε / 2 / M, ε / 2, M, by positivity, by positivity, hm, ?_⟩
  intro Y _ _ _ _ ν _ f q l h θ hθ A parts x t w c u a b d e herr
  have hh := H (fun i => A (f i)) (fun i => A (q i)) l h parts
  have he' := mul_le_mul_of_nonneg_left
    (integrate_error ν a b d e x t w c u (ε / 2 / M) herr) hm.le
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne'] at he'
  simp only [a,b,d,e,x,t,w,c,u,map_add,map_sub,map_smul] at he'
  have hp := pairing_integral ν x (x - (u - (θ : ℂ) • x))
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply] at hp
  rw [← hp, show 2 * (ε / 2) = ε by ring]
  simp only [square_integral, map_add, map_sub, map_smul, ← sub_add, inner_add_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, zero_mul, sub_zero, x,t,w,c,u]
  rw [margin] at hh
  linarith only [hh, he', mul_le_mul_of_nonneg_right hθ (sq_nonneg ‖A (f 0)‖)]

end LeanTheory.CRN.Design.Phase
