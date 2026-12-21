/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Compact flows of limiting trajectories

For a forward solution extended constantly into the past, take limits of
time translates as the translation time tends to infinity. The resulting
complete trajectories form a compact space with the translation flow.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.LimitPaths

open Filter Set
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X]

/-- Compact-open compactness of the Lipschitz paths constrained to a compact set. -/
theorem compact_paths (K : Set X) (hk : IsCompact K) (L : ℝ≥0) :
    IsCompact {f : C(ℝ, X) | (∀ t, f t ∈ K) ∧ LipschitzWith L f} := by
  let S := {f : C(ℝ, X) | (∀ t, f t ∈ K) ∧ LipschitzWith L f}
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' S =
        {f : ℝ → X | ∀ t, f t ∈ K} ∩ {f : ℝ → X | LipschitzWith L f} := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · rintro ⟨hf, hl⟩
        exact ⟨⟨f, hl.continuous⟩, ⟨hf, hl⟩, rfl⟩
    rw [he]
    apply (isCompact_pi_infinite (fun _ : ℝ => hk)).inter_right
    simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
  · apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε / (L + 1 : ℝ), by positivity, ?_⟩
    intro x y hxy i
    apply (i.property.2.dist_le_mul x y).trans_lt
    linarith [(lt_div_iff₀ (show 0 < (L + 1 : ℝ) by positivity)).mp hxy,
      dist_nonneg (x := x) (y := y)]

/-- Time translation of a complete path. -/
def shift (t : ℝ) (f : C(ℝ, X)) : C(ℝ, X) := ⟨fun s => f (t + s), by fun_prop⟩

/-- Joint continuity of time translation. -/
theorem continuous_shift : Continuous (fun z : ℝ × C(ℝ, X) => shift z.1 z.2) := by
  let f : C((ℝ × C(ℝ, X)) × ℝ, X) := ⟨fun z => z.1.2 (z.1.1 + z.2), by fun_prop⟩
  exact f.curry.continuous

/-- Cluster trajectories at arbitrarily late times. -/
def limits (f : C(ℝ, X)) : Set C(ℝ, X) := {g | MapClusterPt g atTop (fun t => shift t f)}

/-- The cluster trajectory space is compact and nonempty. -/
theorem compact_limits (f : C(ℝ, X)) (K : Set X) (hk : IsCompact K)
    (hr : ∀ t, f t ∈ K) (L : ℝ≥0) (hl : LipschitzWith L f) :
    IsCompact (limits f) ∧ (limits f).Nonempty := by
  have hs := compact_paths K hk L
  have ht (t : ℝ) : (∀ s, shift t f s ∈ K) ∧ LipschitzWith L (shift t f) := by
    refine ⟨fun s => hr _, lipschitzWith_iff_dist_le_mul.mpr fun s u => ?_⟩
    simpa only [dist_add_left] using! hl.dist_le_mul (t + s) (t + u)
  constructor
  · apply hs.of_isClosed_subset isClosed_setOfPred_clusterPt
    intro g hg
    obtain ⟨ψ, hψ, _⟩ := MapClusterPt.exists_seq_tendsto hg
    exact hs.isClosed.mem_of_tendsto hψ (Eventually.of_forall fun i => ht (ψ i))
  · obtain ⟨g, _, hg⟩ := hs.exists_mapClusterPt (u := fun t => shift t f) (f := atTop)
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall ht)))
    exact ⟨g, hg⟩


/-- The set of cluster trajectories is invariant under every real shift. -/
theorem shift_mem (f : C(ℝ, X)) (g : limits f) (s : ℝ) : shift s g.val ∈ limits f := by
  obtain ⟨ψ, hψ, ht⟩ := MapClusterPt.exists_seq_tendsto g.property
  have hh : Tendsto (fun n => shift s (shift (ψ n) f)) atTop (𝓝 (shift s g.val)) :=
    continuous_shift.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hψ)
  have he : (fun n => shift s (shift (ψ n) f)) = (fun t => shift t f) ∘ fun n => ψ n + s := by
    ext n t
    simp [shift, add_assoc]
  rw [he] at hh
  exact MapClusterPt.of_comp (tendsto_atTop_add_const_right _ s ht) hh.mapClusterPt

/-- The compact path space carries a real flow, even if the underlying
differential equation has no globally defined backwards flow. -/
def translate (f : C(ℝ, X)) : C(ℝ × limits f, limits f) :=
  ⟨fun z => ⟨shift z.1 z.2.val, shift_mem f z.2 z.1⟩,
    (continuous_shift.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- Translation by zero fixes a path. -/
theorem translate_zero (f : C(ℝ, X)) (g : limits f) : translate f (0, g) = g := by
  ext t
  simp [translate, shift]

/-- The flow law of translation. -/
theorem translate_add (f : C(ℝ, X)) (t s : ℝ) (g : limits f) :
    translate f (t + s, g) = translate f (t, translate f (s, g)) := by
  ext u
  simp [translate, shift, add_comm t s, add_assoc, add_left_comm]

/-- Evaluation at any time belongs to the forward cluster set. -/
theorem cluster (f : C(ℝ, X)) (g : limits f) (t : ℝ) : MapClusterPt (g.val t) atTop f := by
  obtain ⟨ψ, hψ, ht⟩ := MapClusterPt.exists_seq_tendsto g.property
  have h : Tendsto (f ∘ fun n => ψ n + t) atTop (𝓝 (g.val t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hψ
  exact MapClusterPt.of_comp (tendsto_atTop_add_const_right _ t ht) h.mapClusterPt

/-- Continuous differential equations on the tail pass to every limiting
path. It suffices to differentiate a single continuous scalar observable. -/
theorem equation [LocallyCompactSpace X] (f : C(ℝ, X)) (u F : C(X, ℝ))
    (h : ∀ᶠ t in atTop, HasDerivAt (fun s => u (f s)) (F (f t)) t)
    (g : limits f) (t : ℝ) : HasDerivAt (fun s => u (g.val s)) (F (g.val t)) t := by
  obtain ⟨ψ, hψ, ht⟩ := MapClusterPt.exists_seq_tendsto g.property
  have hc (G : C(X, ℝ)) : Tendsto (fun n => G.comp (shift (ψ n) f)) atTop (𝓝 (G.comp g.val)) :=
    (continuous_const.compCM continuous_id).continuousAt.tendsto.comp hψ
  have hd := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hc F)
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (s := Ioi (t - 1))
    (f := fun n s => u (f (ψ n + s))) (g := fun s => u (g.val s))
    (g' := fun s => F (g.val s)) (f' := fun n s => F (f (ψ n + s)))
    isOpen_Ioi hd.tendstoLocallyUniformlyOn _ _ (by simp)
  · obtain ⟨b, hb⟩ := eventually_atTop.1 h
    filter_upwards [ht.eventually (eventually_ge_atTop (b - (t - 1)))] with n hn s hs
    have he := hb (ψ n + s) (by have : t - 1 < s := hs; linarith)
    simpa only [mul_one] using! he.comp s ((hasDerivAt_id' s).const_add (ψ n))
  · exact fun s _ => (continuous_eval_const s).continuousAt.tendsto.comp (hc u)

/-- A forward solution in a compact set gives a nonempty compact metric flow
of complete solutions. Every represented state is a cluster point of the
original solution at positive infinity. No backwards existence or uniqueness
of the vector field is needed. -/
theorem forward {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (hc : Continuous F)
    (y : ℝ → Fin n → ℝ) (K : Set (Fin n → ℝ)) (hk : IsCompact K)
    (hy : ∀ t, 0 < t → y t ∈ K)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (F (y t) i) t) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z)
      (φ : C(ℝ × Z, Z)) (u : C(Z, Fin n → ℝ)), (∀ z, φ (0, z) = z) ∧
      (∀ t s z, φ (t + s, z) = φ (t, φ (s, z))) ∧
      (∀ z, MapClusterPt (u z) atTop y) ∧
      ∀ z t i, HasDerivAt (fun s => u (φ (s, z)) i) (F (u (φ (t, z))) i) t := by
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC _ (hy 1 one_pos))
  let L : ℝ≥0 := ⟨C, hC'⟩
  have hl : LipschitzOnWith L y (Ioi 0) :=
    (convex_Ioi (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => F (y t)) (fun t ht => (hasDerivAt_pi.mpr (hd t ht)).hasDerivWithinAt)
      (fun t ht => hC _ (hy t ht))
  let τ := fun t : ℝ => max 1 t
  have hτ (t : ℝ) : 0 < τ t := one_pos.trans_le (le_max_left _ _)
  have ht : LipschitzWith 1 τ := LipschitzWith.id.const_max 1
  have hl' : LipschitzWith L (y ∘ τ) := by
    intro t s
    refine (hl (hτ t) (hτ s)).trans ?_
    exact mul_le_mul_right (by simpa using ht t s) _
  let f : C(ℝ, Fin n → ℝ) := ⟨y ∘ τ, hl'.continuous⟩
  have he : f =ᶠ[atTop] y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t h
    exact congrArg y (max_eq_right h)
  obtain ⟨hcomp, hne⟩ := compact_limits f K hk (fun t => hy _ (hτ t)) L hl'
  let : MetricSpace (limits f) := TopologicalSpace.metrizableSpaceMetric _
  let u : C(limits f, Fin n → ℝ) :=
    ⟨fun z => z.val 0, (continuous_eval_const _).comp continuous_subtype_val⟩
  refine ⟨limits f, inferInstance, isCompact_iff_compactSpace.mp hcomp, hne.to_subtype,
    translate f, u, translate_zero f, translate_add f, ?_, ?_⟩
  · intro z
    change ClusterPt (z.val 0) (map y atTop)
    rw [← map_congr he]
    exact cluster f z 0
  intro z t i
  let U : C((Fin n → ℝ), ℝ) := ⟨fun x => x i, continuous_apply _⟩
  let G : C((Fin n → ℝ), ℝ) := ⟨fun x => F x i, (continuous_apply i).comp hc⟩
  have hu : ∀ᶠ t in atTop, HasDerivAt (fun s => U (f s)) (G (f t)) t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht'
    have hft : f t = y t := congrArg y (max_eq_right ht'.le)
    rw [hft]
    apply (hd t (one_pos.trans ht') i).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht'] with s hs
    exact congrArg (fun a => y a i) (max_eq_right (le_of_lt hs))
  have eq (s : ℝ) : u (translate f (s, z)) = z.val s := by simp [u, translate, shift]
  simp only [eq]
  exact equation f U G hu z t

end LeanTheory.LimitPaths
