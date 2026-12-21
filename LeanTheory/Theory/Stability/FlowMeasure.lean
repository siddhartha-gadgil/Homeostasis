/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Invariant probability measures for continuous real flows
Use the discrete Krylov–Bogolyubov theorem at reciprocal integer times,
compactness of probability measures, and density of rational times.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.FlowMeasure
open MeasureTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Joint continuity of the flow gives weak continuity of transported measures. -/
theorem continuous_transport (φ : C(ℝ × X, X)) (μ : ProbabilityMeasure X) :
    Continuous (fun t => μ.map (fun x => φ (t, x))) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  let A := ContinuousMap.toLp 1 (μ : Measure X) ℝ (E := ℝ)
  have h : Continuous (fun t => ∫ x, (A ((f.comp φ).curry t)) x ∂(μ : Measure X)) :=
    continuous_integral.comp (A.continuous.comp (f.comp φ).curry.continuous)
  apply h.congr
  intro t
  change (∫ x, (A ((f.comp φ).curry t)) x ∂(μ : Measure X)) =
    ∫ x, f x ∂(μ : Measure X).map (fun x => φ (t, x))
  rw [integral_map (show Continuous (fun x => φ (t, x)) by fun_prop).aemeasurable
    f.continuous.aestronglyMeasurable]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ)
    (μ : Measure X) ((f.comp φ).curry t))

omit [CompactSpace X] in
/-- Invariance at one time implies invariance at every integer multiple. -/
theorem integer_times (φ : C(ℝ × X, X)) (h₀ : ∀ x, φ (0, x) = x)
    (hadd : ∀ t s x, φ (t + s, x) = φ (t, φ (s, x)))
    (μ : ProbabilityMeasure X) (t : ℝ) (ht : μ.map (fun x => φ (t, x)) = μ) (n : ℤ) :
    μ.map (fun x => φ (n * t, x)) = μ := by
  have cont (s : ℝ) : Continuous (fun x => φ (s, x)) := by fun_prop
  have h (s : ℝ) (hs : μ.map (fun x => φ (s, x)) = μ) (m : ℕ) :
      μ.map (fun x => φ (m * s, x)) = μ := by
    induction m with
    | zero =>
      apply ProbabilityMeasure.toMeasure_injective
      simp [h₀, show (fun x : X => x) = id from rfl]
    | succ m ih =>
      have h₁ : MeasurePreserving (fun x => φ (s, x)) (μ : Measure X) μ :=
        ⟨(cont _).measurable, congrArg ProbabilityMeasure.toMeasure hs⟩
      have h₂ : MeasurePreserving (fun x => φ (m * s, x)) (μ : Measure X) μ :=
        ⟨(cont _).measurable, congrArg ProbabilityMeasure.toMeasure ih⟩
      apply ProbabilityMeasure.toMeasure_injective
      simp only [Nat.cast_succ, add_mul, one_mul, hadd]
      exact (h₂.comp h₁).map_eq
  have neg : μ.map (fun x => φ (-t, x)) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have he : (μ : Measure X).map (fun x => φ (t, x)) = μ :=
      congrArg ProbabilityMeasure.toMeasure ht
    conv_lhs => rhs; rw [← he]
    rw [Measure.map_map (cont _).measurable (cont _).measurable]
    have hid : (fun x => φ (-t, x)) ∘ (fun x => φ (t, x)) = id := by
      funext x
      simp [← hadd, h₀]
    rw [hid, Measure.map_id]
  cases n with
  | ofNat m => simpa using h t ht m
  | negSucc m =>
    rw [show ((Int.negSucc m : ℤ) : ℝ) * t = ↑(m + 1 : ℕ) * (-t) by push_cast; ring]
    exact h (-t) neg (m + 1)


/-- Every continuous real flow on a nonempty compact metric space preserves
a Borel probability measure simultaneously at all real times. -/
theorem invariant_probability [Nonempty X] (φ : C(ℝ × X, X))
    (h₀ : ∀ x, φ (0, x) = x) (hadd : ∀ t s x, φ (t + s, x) = φ (t, φ (s, x))) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving (fun x => φ (t, x)) μ μ := by
  have cont (s : ℝ) : Continuous (fun x => φ (s, x)) := by fun_prop
  let K := fun n : ℕ => {μ : ProbabilityMeasure X |
    μ.map (fun x => φ (1 / (n + 1 : ℝ), x)) = μ}
  have cl (n : ℕ) : IsClosed (K n) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (cont _)) continuous_id
  have ne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨μ, hμ, _, hprob⟩ := exists_measurePreserving_probabilityMeasure
      (cont (1 / (n + 1 : ℝ)))
    exact ⟨⟨μ, hprob⟩, ProbabilityMeasure.toMeasure_injective hμ.map_eq⟩
  have incl (i j : ℕ) : K (i * j + i + j) ⊆ K i := by
    intro μ hμ
    have h := integer_times φ h₀ hadd μ (1 / (↑(i * j + i + j : ℕ) + 1)) hμ (↑j + 1)
    have eq : ((↑j + 1 : ℤ) : ℝ) * (1 / (↑(i * j + i + j : ℕ) + 1)) = 1 / (i + 1 : ℝ) := by
      push_cast
      field_simp
      ring
    rw [eq] at h
    exact h
  have dir : Directed (fun a b => a ⊇ b) K := by
    intro i j
    refine ⟨i * j + i + j, incl i j, ?_⟩
    rw [show i * j + i + j = j * i + j + i by ring]
    exact incl j i
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K dir ne (fun n => (cl n).isCompact) cl
  have all (t : ℝ) : μ.map (fun x => φ (t, x)) = μ := by
    refine Rat.denseRange_cast.induction_on (p := fun s : ℝ => μ.map (fun x => φ (s, x)) = μ)
      t ?_ ?_
    · exact isClosed_eq (continuous_transport φ μ) continuous_const
    intro q
    have hden := q.den_pos
    have hn : μ ∈ K (q.den - 1) := Set.mem_iInter.mp hμ _
    have h := integer_times φ h₀ hadd μ (1 / (↑(q.den - 1 : ℕ) + 1)) hn q.num
    rw [show (↑(q.den - 1 : ℕ) : ℝ) + 1 = q.den by
      exact_mod_cast Nat.sub_add_cancel hden, ← mul_div_assoc, mul_one, ← Rat.cast_def] at h
    exact h
  exact ⟨μ, inferInstance, fun t =>
    ⟨(cont t).measurable, congrArg ProbabilityMeasure.toMeasure (all t)⟩⟩

omit [CompactSpace X] [BorelSpace X] in
/-- An almost everywhere vanishing countable family vanishes for all times
on almost every trajectory. Countably many time tests suffice by continuity. -/
theorem zero_paths (φ : C(ℝ × X, X)) (μ : Measure X)
    (hp : ∀ t, MeasurePreserving (fun x => φ (t, x)) μ μ)
    {ι : Type*} [Countable ι] (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hz : ∀ i, ∀ᵐ x ∂μ, f i x = 0) :
    ∀ᵐ x ∂μ, ∀ t i, f i (φ (t, x)) = 0 := by
  have h : ∀ᵐ x ∂μ, ∀ q : ℚ, ∀ i, f i (φ (q, x)) = 0 := by
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro i
    exact (hp q).quasiMeasurePreserving.ae (hz i)
  filter_upwards [h] with x hx t i
  exact Rat.denseRange_cast.induction_on (p := fun s : ℝ => f i (φ (s, x)) = 0) t
    (isClosed_eq ((hf i).comp (show Continuous (fun s : ℝ => φ (s, x)) by fun_prop))
      continuous_const) (fun q => hx q i)

end LeanTheory.FlowMeasure
