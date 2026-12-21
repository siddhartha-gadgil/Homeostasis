/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZWindowIntegral
public import LeanTheory.Design.EnvZFlow

/-! # Phase estimates for the occupation measure of a path -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped InnerProductSpace Topology
open MeasureTheory Set Filter

universe v
variable {Y : Type v} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (γ : C(ℝ, Y)) (a b : ℝ)

/-- Time spent in each set during one observation window. -/
def occupation : Measure Y := (volume.restrict (Ioc a b)).map γ

instance occupation_finite : IsFiniteMeasure (occupation γ a b) := by
  unfold occupation
  infer_instance

/-- Integrals along the path, with no normalization by duration. -/
theorem occupation_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    (hab : a ≤ b) (f : Y → E) (hf : Continuous f) :
    (∫ z, f z ∂occupation γ a b) = ∫ t in a..b, f (γ t) := by
  rw [occupation, integral_map γ.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable, intervalIntegral.integral_of_le hab]

/-- The mean derivative identity with its boundary term retained. -/
theorem occupation_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    [CompleteSpace E] (hab : a ≤ b) (f g : Y → E) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => f (γ s)) (g (γ t)) t) :
    (∫ z, g z ∂occupation γ a b) = f (γ b) - f (γ a) := by
  rw [occupation_integral γ a b hab g hg]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hf.comp γ.continuous).continuousOn hd ((hg.comp γ.continuous).intervalIntegrable _ _)

variable [CompactSpace Y]

/-- Integration by parts in the complex Hilbert space used by the phase estimate. -/
theorem occupation_gram {ι : Type*} (hab : a ≤ b) (f q : ι → C(Y, ℂ))
    (hd : ∀ i t, t ∈ Ioo a b → HasDerivAt (fun s => f i (γ s)) (q i (γ t)) t) :
    let A := ContinuousMap.toLp 2 (occupation γ a b) ℂ (E := ℂ)
    ∀ i j, ⟪A (q i), A (f j)⟫_ℂ + ⟪A (f i), A (q j)⟫_ℂ =
      ⟪f i (γ b), f j (γ b)⟫_ℂ - ⟪f i (γ a), f j (γ a)⟫_ℂ := by
  intro A i j
  let ν := occupation γ a b
  have pair (p r : C(Y, ℂ)) : ⟪A p, A r⟫_ℂ = ∫ z, ⟪p z, r z⟫_ℂ ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν p,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν r] with z hz hz'
    exact congrArg₂ (inner ℂ) hz hz'
  have hi (p r : C(Y, ℂ)) : Integrable (fun z => ⟪p z, r z⟫_ℂ) ν :=
    (p.continuous.inner r.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [pair, pair, ← integral_add (hi _ _) (hi _ _)]
  apply occupation_derivative γ a b hab (fun z => ⟪f i z, f j z⟫_ℂ) _
    (by fun_prop) (by fun_prop)
  intro t ht
  rw [add_comm]
  exact (hd i t ht).inner ℂ (hd j t ht)


omit [MeasurableSpace Y] [BorelSpace Y] in
/-- On a compact set the two traces have a uniform cost, independent of the
observation time, the path and its derivatives. -/
theorem trace_cost (C D F g v U J O r ε M : ℝ) (f : Fin 5 → C(Y, ℂ)) :
    ∃ B : ℝ, ∀ y z : Y,
      margin C D F g v U J O r ε M (fun i => f i y) (fun i => f i y / 2) +
      margin C D F g v U J O r ε M (fun i => f i z) (fun i => -f i z / 2) ≤ B := by
  let H := fun w : Y × Y =>
    margin C D F g v U J O r ε M (fun i => f i w.1) (fun i => f i w.1 / 2) +
    margin C D F g v U J O r ε M (fun i => f i w.2) (fun i => -f i w.2 / 2)
  have hc : Continuous H := by unfold H margin; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_univ.image hc).bddAbove
  exact ⟨B, fun y z => hB ⟨(y,z), mem_univ _, rfl⟩⟩

/-- Finite-time lower bound for the physical pairing of the balanced eight-species
system. The coefficient neighborhood and coercivity constant are uniform. -/
theorem occupation_estimate (p : Rates) (r : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) :
    ∃ N ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧
    ∀ {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (k : Fin 11 → ℝ) (m E R : ℝ) (y : C(Y, Fin 8 → ℝ)), k 0 ≠ 0 →
    (∀ z, envzCons (y z) = ![E, R]) → (∀ z, coefficients k m (y z) ∈ N) →
    let d := fun z => velocity k m E R (y z)
    ∃ B : ℝ, ∀ (γ : C(ℝ, Y)) (l h : ℝ), l ≤ h →
    (∀ t ∈ Ioo l h, ∀ i, HasDerivAt (fun s => y (γ s) i) (d (γ t) i) t) →
    let ν := occupation γ l h
    let a := fun z => d z 0 + d z 7
    let S := fun i => ∫ z, (group (k 10 / k 0 - p 8) (d z) i) ^ 2 ∂ν
    ε * (S 0 + S 1 + S 2 + S 3 + S 4) + (∫ z, (a z) ^ 2 ∂ν) / 8 ≤
      (∫ z, a z * (d z 0 - d z 6) ∂ν) + B := by
  obtain ⟨η, ε, M, hη, hε, _, H⟩ := window_bound.{v} _ _ _ _ _ _ _ _ _
    hc hd hf hg hv hu hj ho hr
  have hh := tangent_near (p 8) p η hη
  have ht : ∀ᶠ k : Rates in 𝓝 p, p 8 - 1 / 8 < k 8 :=
    (isOpen_lt continuous_const (continuous_apply 8)).mem_nhds (by
      change p 8 - 1 / 8 < p 8
      linarith)
  refine ⟨_, hh.and ht, ε, hε, ?_⟩
  intro Y _ _ _ _ k m E R y ha hy hk d
  let θ := k 10 / k 0 - p 8
  have hd' (i : Fin 8) : Continuous (fun z => d z i) := by
    fin_cases i <;> simp only [d, velocity, envz_field, Fin.isValue] <;> fun_prop
  let f : Fin 5 → C(Y, ℂ) := fun i => ⟨fun z => ↑(signals k m θ (y z) i), by
    fin_cases i <;> simp only [signals, Fin.isValue] <;> fun_prop⟩
  let q : Fin 5 → C(Y, ℂ) := fun i => ⟨fun z => ↑(slopes k m θ (y z) (d z) i), by
    fin_cases i <;> simp only [slopes, Fin.isValue] <;> fun_prop (disch := exact hd' _)⟩
  obtain ⟨B, hB⟩ := trace_cost (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
    (p 7) r (2 * ε) M f
  refine ⟨B, ?_⟩
  intro γ l h hl hdy ν a S
  have hθ : -(1 / 8) ≤ θ := by
    have hy : p 8 - 1 / 8 < k 10 / k 0 := (hk (γ l)).2
    unfold θ
    linarith
  have parts := occupation_gram γ l h hl f q
    (fun i t ht => (signal_derivatives k m θ (fun s => y (γ s)) _
      t (hdy t ht) i).ofReal_comp)
  have H' := H ν f q (fun i => f i (γ l)) (fun i => f i (γ h)) θ hθ parts
  have he (z : Y) : (q 1 z, q 2 z, q 3 z, q 4 z + (p 8 : ℂ) * q 0 z) =
      tangent (p 8) (coefficients k m (y z)) (f 0 z, f 1 z, f 2 z, f 3 z, f 4 z) :=
    velocity_tangent k m (p 8) E R (y z) ha (hy z)
  have fs (i : Fin 5) : (∫ z, ‖f i z‖ ^ 2 ∂ν) = S i := by
    apply integral_congr_ae
    filter_upwards with z
    change ‖(↑(signals k m θ (y z) i) : ℂ)‖ ^ 2 = group θ (d z) i ^ 2
    rw [← grouped_velocity k m θ E R, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi : (∫ z, (⟪f 0 z, f 0 z - (f 4 z - (θ : ℂ) • f 0 z)⟫_ℂ).re ∂ν) =
      ∫ z, a z * (d z 0 - d z 6) ∂ν := by
    apply integral_congr_ae
    filter_upwards with z
    have hf' (i : Fin 5) : f i z = ↑(group θ (d z) i) :=
      congrArg (fun g : Fin 5 → ℝ => (g i : ℂ)) (grouped_velocity k m θ E R (y z)).symm
    rw [hf', hf']
    simp [group, a]
    ring
  apply le_trans _ (add_le_add le_rfl (hB (γ l) (γ h)))
  rw [← hi, ← add_assoc]
  change ε * (S 0 + S 1 + S 2 + S 3 + S 4) + S 0 / 8 ≤ _
  simp only [← fs]
  apply H'
  intro z
  have hs := (hk z).1 (f 0 z, f 1 z, f 2 z, f 3 z, f 4 z)
  rw [← he z, show (p 8 : ℂ) * q 0 z = (p 7 : ℂ) * r * q 0 z by
    rw [hρ, Complex.ofReal_mul], residual_identity p r hρ hb hm] at hs
  exact hs

end LeanTheory.CRN.Design.Phase
