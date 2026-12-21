/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTangent
public import LeanTheory.Design.EnvZGrowth

/-! # Bridge from balanced EnvZ mass action to the differentiated equations -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

/-- Eight-species velocity with balanced replacement as in Growth.Steady. -/
def velocity (k : Fin 11 → ℝ) (m E R : ℝ) (y : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  envzNet.massActionField k y i + m * (![0, E, 0, 0, R, 0, 0, 0] i - y i)

/-- The local coefficient vector in Phase.tangent. -/
def coefficients (k : Fin 11 → ℝ) (m : ℝ) (y : Fin 8 → ℝ) : Rates :=
  ![k 2, k 3, k 4, k 5 * y 4, k 5 * y 3, k 6, k 7, k 10, k 10 / k 0, k 1, m]

/-- Derivatives of X, t, p+c, c and u + θ X in terms of the species velocities. -/
def group (θ : ℝ) (d : Fin 8 → ℝ) : Fin 5 → ℝ :=
  ![d 0 + d 7, d 2, d 3 + d 5, d 5, d 6 + d 7 + θ * (d 0 + d 7)]

/-- Polynomial expression for the five signals. -/
def signals (k : Fin 11 → ℝ) (m θ : ℝ) (y : Fin 8 → ℝ) : Fin 5 → ℝ :=
  let x := k 1 * y 1 - k 0 * y 0 - m * (y 0 + y 7)
  ![x, k 2 * y 1 - (k 3 + k 4 + m) * y 2,
    k 4 * y 2 - k 7 * y 5 - m * (y 3 + y 5),
    k 5 * y 3 * y 4 - (k 6 + k 7 + m) * y 5,
    k 7 * y 5 - k 10 * y 7 - m * (y 6 + y 7) + θ * x]

/-- Derivative of the five signals in direction d. -/
def slopes (k : Fin 11 → ℝ) (m θ : ℝ) (y d : Fin 8 → ℝ) : Fin 5 → ℝ :=
  let x := k 1 * d 1 - k 0 * d 0 - m * (d 0 + d 7)
  ![x, k 2 * d 1 - (k 3 + k 4 + m) * d 2,
    k 4 * d 2 - k 7 * d 5 - m * (d 3 + d 5),
    k 5 * d 3 * y 4 + k 5 * y 3 * d 4 - (k 6 + k 7 + m) * d 5,
    k 7 * d 5 - k 10 * d 7 - m * (d 6 + d 7) + θ * x]

/-- No restriction on the synthesis totals is needed for these five rows. -/
theorem grouped_velocity (k : Fin 11 → ℝ) (m θ E R : ℝ) (y : Fin 8 → ℝ) :
    group θ (velocity k m E R y) = signals k m θ y := by
  funext i
  fin_cases i <;> simp [group, velocity, envz_field, signals] <;> ring

/-- On the prescribed totals, the velocity lies in the kernel of both totals. -/
theorem velocity_totals (k : Fin 11 → ℝ) (m E R : ℝ) (y : Fin 8 → ℝ)
    (hy : envzCons y = ![E, R]) : envzCons (velocity k m E R y) = 0 := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun hy 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun hy 1
  subst E R
  funext i
  fin_cases i <;> simp [envzCons, velocity, envz_field] <;> ring

/-- Differentiate the observables using only the trajectory derivative at one time. -/
theorem signal_derivatives (k : Fin 11 → ℝ) (m θ : ℝ) (y : ℝ → Fin 8 → ℝ)
    (d : Fin 8 → ℝ) (t : ℝ) (h : ∀ i, HasDerivAt (fun s => y s i) (d i) t) (i : Fin 5) :
    HasDerivAt (fun s => signals k m θ (y s) i) (slopes k m θ (y t) d i) t := by
  have hx := ((h 1).const_mul (k 1) |>.sub ((h 0).const_mul (k 0))).sub
    (((h 0).add (h 7)).const_mul m)
  fin_cases i
  · exact hx
  · exact ((h 1).const_mul (k 2)).sub ((h 2).const_mul (k 3 + k 4 + m))
  · exact (((h 2).const_mul (k 4)).sub ((h 5).const_mul (k 7))).sub
      (((h 3).add (h 5)).const_mul m)
  · exact (((h 3).const_mul (k 5)).mul (h 4)).sub ((h 5).const_mul (k 6 + k 7 + m))
  · exact ((((h 5).const_mul (k 7)).sub ((h 7).const_mul (k 10))).sub
      (((h 6).add (h 7)).const_mul m)).add (hx.const_mul θ)


/-- Differentiating the grouped equations gives the four rows used in
nearby_estimate, with the actual transfer speeds and no residual assumptions. -/
theorem velocity_tangent (k : Fin 11 → ℝ) (m ρ E R : ℝ) (y : Fin 8 → ℝ)
    (ha : k 0 ≠ 0) (hy : envzCons y = ![E, R]) :
    let θ := k 10 / k 0 - ρ
    let f := signals k m θ y
    let q := slopes k m θ y (velocity k m E R y)
    ((q 1 : ℂ), (q 2 : ℂ), (q 3 : ℂ), (q 4 : ℂ) + ρ * q 0) =
      tangent ρ (coefficients k m y) (f 0, f 1, f 2, f 3, f 4) := by
  intro θ f q
  let d := velocity k m E R y
  have h := velocity_totals k m E R y hy
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun h 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun h 1
  have hz : d 1 = -(d 0 + d 7 + d 2 + (d 3 + d 5)) := by linarith
  have hr' : d 4 = -(d 6 + d 7 + d 5) := by linarith
  have hf : f = group θ d := (grouped_velocity k m θ E R y).symm
  have hq : q = slopes k m θ y d := rfl
  rw [hf, hq]
  simp only [slopes, Fin.isValue, hz, neg_add_rev, hr', Matrix.cons_val_one, Matrix.cons_val_zero,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
    Matrix.cons_val, Complex.ofReal_div, tangent, coefficients, group, add_sub_cancel_right,
    Prod.ext_iff, sub_left_inj, true_and, θ]
  refine ⟨by ring, ?_⟩
  have hn := Complex.ofReal_ne_zero.mpr ha
  field_simp
  ring


open MeasureTheory
open scoped Topology InnerProductSpace

universe v

/-- In a neighborhood of the frozen coefficients, every compact invariant
realization of the eight-species balanced mass-action equations satisfies
the physical pairing estimate for X = a+h and a−y, and a bound on the
five corrected signal energies. -/
theorem flow_estimate (p : Rates) (r : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) :
    ∃ N ∈ 𝓝 p, ∃ B : ℝ, 0 < B ∧
    ∀ {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (ν : Measure Y) [IsFiniteMeasure ν] (φ : C(ℝ × Y, Y)),
    (∀ z, φ (0, z) = z) → (∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν) →
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(Y, Fin 8 → ℝ)), k 0 ≠ 0 →
    (∀ z, envzCons (y z) = ![E, R]) → (∀ z, coefficients k m (y z) ∈ N) →
    let d := fun z => velocity k m E R (y z)
    (∀ z t i, HasDerivAt (fun s => y (φ (s, z)) i) (d (φ (t, z)) i) t) →
    let a := fun z => d z 0 + d z 7
    let S := fun i => ∫ z, (group (k 10 / k 0 - p 8) (d z) i) ^ 2 ∂ν
    (∫ z, (a z) ^ 2 ∂ν) / 8 ≤ (∫ z, a z * (d z 0 - d z 6) ∂ν) ∧
      S 0 + S 1 + S 2 + S 3 + S 4 ≤ B * S 0 := by
  obtain ⟨N, hn, B, hB, h⟩ := nearby_estimate.{v} p r hc hd hf hg hv hu hj ho hr hρ hb hm
  refine ⟨N, hn, B, hB, ?_⟩
  intro Y _ _ _ _ ν _ φ h₀ hp k m E R y ha hy hk d hdy a S
  let θ := k 10 / k 0 - p 8
  have hd' (i : Fin 8) : Continuous (fun z => d z i) := by
    fin_cases i <;> simp only [d, velocity, envz_field, Fin.isValue] <;> fun_prop
  let f : Fin 5 → C(Y, ℂ) := fun i => ⟨fun z => ↑(signals k m θ (y z) i), by
    fin_cases i <;> simp only [signals, Fin.isValue] <;> fun_prop⟩
  let q : Fin 5 → C(Y, ℂ) := fun i => ⟨fun z => ↑(slopes k m θ (y z) (d z) i), by
    fin_cases i <;> simp only [slopes, Fin.isValue] <;> fun_prop (disch := exact hd' _)⟩
  have hh := h ν φ h₀ hp f q (fun z => coefficients k m (y z)) θ hk
    (fun _ => (add_sub_cancel _ _).symm)
    (fun i z t => (signal_derivatives k m θ (fun s => y (φ (s, z))) _
      t (hdy z t) i).ofReal_comp)
    (fun z => velocity_tangent k m (p 8) E R (y z) ha (hy z))
  have fs (i : Fin 5) : (∫ z, ‖f i z‖ ^ 2 ∂ν) = S i := by
    apply integral_congr_ae
    filter_upwards with z
    change ‖(↑(signals k m θ (y z) i) : ℂ)‖ ^ 2 = group θ (d z) i ^ 2
    rw [← grouped_velocity k m θ E R, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, by simpa only [fs] using hh.2⟩
  rw [fs 0] at hh
  apply hh.1.trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  have hf' (i : Fin 5) : f i z = ↑(group θ (d z) i) :=
    congrArg (fun g : Fin 5 → ℝ => (g i : ℂ)) (grouped_velocity k m θ E R (y z)).symm
  rw [hf', hf']
  simp [group, a]
  ring

end LeanTheory.CRN.Design.Phase
