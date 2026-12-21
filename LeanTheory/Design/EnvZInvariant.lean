/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPerturbation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration by parts on finite spans of observables
The infinitesimal derivative can leave the span. Differentiability is needed
only for the generating signals at time zero.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped InnerProductSpace
open MeasureTheory

/-- Restrict differentiation of isometric translates to a span, with no
choice of coordinates and no linear independence hypothesis. -/
theorem generator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [SMulCommClass ℝ ℂ E]
    (T : ℝ → E →ₗᵢ[ℂ] E) (h₀ : ∀ z, T 0 z = z)
    (s : Set E) (hd : ∀ z ∈ s, DifferentiableAt ℝ (fun t => T t z) 0) :
    ∃ L : Submodule.span ℂ s →ₗ[ℂ] E,
      (∀ z : Submodule.span ℂ s, HasDerivAt (fun t => T t z) (L z) 0) ∧
      ∀ y z : Submodule.span ℂ s, ⟪L y, (z : E)⟫_ℂ = -⟪(y : E), L z⟫_ℂ := by
  let D := fun z : E => deriv (fun t => T t z) 0
  have diff (z : E) (hz : z ∈ Submodule.span ℂ s) :
      DifferentiableAt ℝ (fun t => T t z) 0 := by
    induction hz using Submodule.span_induction with
    | mem z h => exact hd z h
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using! hx.add hy
    | smul a x _ hx => simpa only [map_smul] using! (hx.hasDerivAt.const_smul a).differentiableAt
  have hd' (z : Submodule.span ℂ s) : HasDerivAt (fun t => T t z) (D z) 0 :=
    (diff z z.property).hasDerivAt
  let L : Submodule.span ℂ s →ₗ[ℂ] E :=
    { toFun := fun z => D z
      map_add' := by
        intro x y
        apply (hd' (x + y)).unique
        simpa only [Submodule.coe_add, map_add] using! (hd' x).add (hd' y)
      map_smul' := by
        intro a x
        apply (hd' (a • x)).unique
        simpa only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply] using!
          (hd' x).const_smul a }
  refine ⟨L, hd', fun y z => ?_⟩
  have hh := (hd' y).inner ℂ (hd' z)
  simp only [h₀, LinearIsometry.inner_map_map] at hh
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans
    (hh.unique (hasDerivAt_const _ _)))


variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Jointly continuous pointwise time derivatives give a derivative in the uniform norm. -/
theorem uniform_derivative (f g : C(ℝ × X, ℂ))
    (h : ∀ x t, HasDerivAt (fun s => f (s, x)) (g (t, x)) t) :
    HasDerivAt (fun t => f.curry t) (g.curry 0) 0 := by
  have eq : (fun t => f.curry t) =
      (fun t => (∫ s in (0 : ℝ)..t, g.curry s) + f.curry 0) := by
    funext t
    ext x
    have hi := (ContinuousMap.evalCLM ℝ (M := ℂ) x).intervalIntegral_comp_comm
      (g.curry.continuous.intervalIntegrable 0 t (μ := volume))
    have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (fun s _ => h x s)
      ((show Continuous (fun s => g (s, x)) by fun_prop).intervalIntegrable 0 t)
    change f (t, x) = (ContinuousMap.evalCLM ℝ x) (∫ s in (0 : ℝ)..t, g.curry s) + f (0, x)
    rw [← hi]
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + f (0, x)) hj.symm)
  rw [eq]
  have hc := g.curry.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The L² derivative of an observable under a continuous measure-preserving flow. -/
theorem translate_derivative (φ : C(ℝ × X, X)) (h₀ : ∀ x, φ (0, x) = x)
    (hp : ∀ t, MeasurePreserving (fun x => φ (t, x)) μ μ)
    (f g : C(X, ℂ)) (h : ∀ x t, HasDerivAt (fun s => f (φ (s, x))) (g (φ (t, x))) t) :
    HasDerivAt (fun t => Lp.compMeasurePreservingₗᵢ ℂ _ (hp t)
      (ContinuousMap.toLp 2 μ ℂ f)) (ContinuousMap.toLp 2 μ ℂ g) 0 := by
  let A := ContinuousMap.toLp 2 μ ℂ (E := ℂ)
  have eq : (fun t => Lp.compMeasurePreservingₗᵢ ℂ _ (hp t) (A f)) =
      (fun t => A ((f.comp φ).curry t)) := by
    funext t
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (A f) (hp t)).trans
      (((hp t).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)).trans
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ ((f.comp φ).curry t)).symm)
  have hg : (g.comp φ).curry 0 = g := by ext x; simp [h₀]
  have hh := uniform_derivative (f.comp φ) (g.comp φ) h
  rw [hg] at hh
  rw [eq]
  exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hh


/-- The span of any family of observables has a well-defined skew derivative
into the ambient L² space, even if the observables agree almost everywhere.
For a finite family the span is finite dimensional. -/
theorem invariant_span (φ : C(ℝ × X, X)) (h₀ : ∀ x, φ (0, x) = x)
    (hp : ∀ t, MeasurePreserving (fun x => φ (t, x)) μ μ)
    {ι : Type*} (f g : ι → C(X, ℂ))
    (h : ∀ i x t, HasDerivAt (fun s => f i (φ (s, x))) (g i (φ (t, x))) t) :
    let A := ContinuousMap.toLp 2 μ ℂ (E := ℂ)
    let K := Submodule.span ℂ (Set.range (fun i => A (f i)))
    ∃ L : K →ₗ[ℂ] Lp ℂ 2 μ,
      (∀ y z : K, ⟪L y, (z : Lp ℂ 2 μ)⟫_ℂ = -⟪(y : Lp ℂ 2 μ), L z⟫_ℂ) ∧
      ∀ i, L ⟨A (f i), Submodule.subset_span (Set.mem_range_self i)⟩ = A (g i) := by
  intro A K
  let T : ℝ → Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    fun t => Lp.compMeasurePreservingₗᵢ ℂ _ (hp t)
  have hid (z : Lp ℂ 2 μ) : T 0 z = z := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving z (hp 0)).trans
      (Filter.Eventually.of_forall fun x => by simp [h₀])
  have hd (z : Lp ℂ 2 μ) (hz : z ∈ Set.range (fun i => A (f i))) :
      DifferentiableAt ℝ (fun t => T t z) 0 := by
    obtain ⟨i, rfl⟩ := hz
    exact (translate_derivative μ φ h₀ hp (f i) (g i) (h i)).differentiableAt
  obtain ⟨L, hl, hsk⟩ := generator T hid _ hd
  refine ⟨L, hsk, fun i => ?_⟩
  exact (hl ⟨A (f i), Submodule.subset_span (Set.mem_range_self i)⟩).unique
    (translate_derivative μ φ h₀ hp (f i) (g i) (h i))


/-- Express the real pairing on continuous observables by ordinary integration. -/
theorem pairing_integral (f g : C(X, ℂ)) :
    (⟪ContinuousMap.toLp 2 μ ℂ f, ContinuousMap.toLp 2 μ ℂ g⟫_ℂ).re =
      ∫ z, (⟪f z, g z⟫_ℂ).re ∂μ := by
  rw [L2.inner_def]
  have eq : (∫ z, ⟪(ContinuousMap.toLp 2 μ ℂ f : Lp ℂ 2 μ) z,
      (ContinuousMap.toLp 2 μ ℂ g : Lp ℂ 2 μ) z⟫_ℂ ∂μ) =
      ∫ z, ⟪f z, g z⟫_ℂ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g] with z hz hz'
    rw [hz, hz']
  rw [eq]
  have h : Integrable (fun z => ⟪f z, g z⟫_ℂ) μ :=
    (f.continuous.inner g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (Complex.reCLM.integral_comp_comm h).symm

/-- The L² norm of a continuous observable. -/
theorem square_integral (f : C(X, ℂ)) :
    (∫ z, ‖f z‖ ^ 2 ∂μ) = ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using (pairing_integral μ f f).symm

/-- Pointwise relative error in the four rows implies the same relative L² bound. -/
theorem integrate_error (a b d e x t w c u : C(X, ℂ)) (η : ℝ)
    (h : ∀ z, ‖a z‖ ^ 2 + ‖b z‖ ^ 2 + ‖d z‖ ^ 2 + ‖e z‖ ^ 2 ≤
      η * (‖x z‖ ^ 2 + ‖t z‖ ^ 2 + ‖w z‖ ^ 2 + ‖c z‖ ^ 2 + ‖u z‖ ^ 2)) :
    let A := ContinuousMap.toLp 2 μ ℂ (E := ℂ)
    ‖A a‖ ^ 2 + ‖A b‖ ^ 2 + ‖A d‖ ^ 2 + ‖A e‖ ^ 2 ≤
      η * (‖A x‖ ^ 2 + ‖A t‖ ^ 2 + ‖A w‖ ^ 2 + ‖A c‖ ^ 2 + ‖A u‖ ^ 2) := by
  have hi (f : X → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono (μ := μ) (hi _ (by fun_prop)) (hi _ (by fun_prop)) h
  simp (disch := apply hi; fun_prop) only [integral_const_mul, integral_add, square_integral] at hh
  exact hh


universe v

/-- Averaged physical estimate from pointwise derivative rows on a compact invariant
space. The five entries of f are x, t, w, c, u in that order, with u corrected.
The constants work for every finite invariant measure and every such flow. -/
theorem observable_bound (C D F g v U J O r : ℝ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hg : 0 < g)
    (hv : 0 < v) (hu : 0 < U) (hj : 0 < J) (ho : 0 ≤ O) (hr : 0 ≤ r) :
    ∃ η B : ℝ, 0 < η ∧ 0 < B ∧
    ∀ {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (ν : Measure Y) [IsFiniteMeasure ν] (φ : C(ℝ × Y, Y)),
    (∀ z, φ (0, z) = z) → (∀ t, MeasurePreserving (fun z => φ (t, z)) ν ν) →
    ∀ (f q : Fin 5 → C(Y, ℂ)) (θ : ℝ), -(1 / 8) ≤ θ →
    (∀ i z t, HasDerivAt (fun s => f i (φ (s, z))) (q i (φ (t, z))) t) →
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
    (∫ z, ‖x z‖ ^ 2 ∂ν) / 8 ≤ (∫ z, (⟪x z, x z - (u z - (θ : ℂ) • x z)⟫_ℂ).re ∂ν) ∧
    (∫ z, ‖x z‖ ^ 2 ∂ν) + (∫ z, ‖t z‖ ^ 2 ∂ν) + (∫ z, ‖w z‖ ^ 2 ∂ν) +
      (∫ z, ‖c z‖ ^ 2 ∂ν) + (∫ z, ‖u z‖ ^ 2 ∂ν) ≤ B * (∫ z, ‖x z‖ ^ 2 ∂ν) := by
  obtain ⟨ε, η, he, hη, h⟩ := perturbation.{v} C D F g v U J O r hc hd hf hg hv hu hj ho hr
  refine ⟨η, (3 * ε / 2 + 1) / ε ^ 2, hη, by positivity, ?_⟩
  intro Y _ _ _ _ ν _ φ h₀ hp f q θ hθ hq x t w c u a b d e herr
  let A := ContinuousMap.toLp 2 ν ℂ (E := ℂ)
  let K := Submodule.span ℂ (Set.range (fun i => A (f i)))
  let : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let Z : Fin 5 → K := fun i => ⟨A (f i), Submodule.subset_span (Set.mem_range_self i)⟩
  obtain ⟨L, skew, hL⟩ := invariant_span ν φ h₀ hp f q hq
  have hl (i : Fin 5) : L (Z i) = A (q i) := hL i
  have hz (i : Fin 5) : (Z i : Lp ℂ 2 ν) = A (f i) := rfl
  have H := h K L skew (Z 0) (Z 1) (Z 2) (Z 3) (Z 4) (A a) (A b) (A d) (A e)
    (by simp only [a, hl, hz, map_add, map_smul]; rfl)
    (by simp only [b, hl, hz, map_sub, map_smul]; rfl)
    (by simp only [d, hl, hz, map_add, map_sub, map_smul]; rfl)
    (by simp only [e, hl, hz, map_add, map_sub, map_smul]; rfl)
    (integrate_error ν a b d e x t w c u η herr)
  let S := ‖A x‖ ^ 2 + ‖A t‖ ^ 2 + ‖A w‖ ^ 2 + ‖A c‖ ^ 2 + ‖A u‖ ^ 2
  have hs : ‖A u‖ ^ 2 ≤ S := le_add_of_nonneg_left (by positivity)
  have hh := recover (A x) (A u) (A (u - (θ : ℂ) • x)) ε S θ he hs hθ
    (by rw [map_sub, map_smul]) H
  rw [← map_sub, pairing_integral] at hh
  simp only [square_integral]
  exact hh

end LeanTheory.CRN.Design.Phase
