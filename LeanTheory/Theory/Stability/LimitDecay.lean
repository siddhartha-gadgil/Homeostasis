/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Stability.LimitPaths
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Every cluster state lifts to a complete trajectory -/

@[expose] public section
noncomputable section
namespace LeanTheory.LimitPaths

open Filter Set
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X]

/-- Prescribe the value at time zero of a limiting trajectory. -/
theorem lift_cluster (f : C(ℝ, X)) (K : Set X) (hk : IsCompact K)
    (hr : ∀ t, f t ∈ K) (L : ℝ≥0) (hl : LipschitzWith L f)
    (w : X) (hw : MapClusterPt w atTop f) :
    ∃ g : limits f, g.val 0 = w := by
  obtain ⟨ψ,hψ,ht⟩ := MapClusterPt.exists_seq_tendsto hw
  have hs := compact_paths K hk L
  have hp (t : ℝ) : (∀ s, shift t f s ∈ K) ∧ LipschitzWith L (shift t f) := by
    refine ⟨fun s => hr _, lipschitzWith_iff_dist_le_mul.mpr fun s u => ?_⟩
    simpa only [dist_add_left] using! hl.dist_le_mul (t + s) (t + u)
  obtain ⟨g,_,φ,hφ,hg⟩ := hs.tendsto_subseq (fun n => hp (ψ n))
  have hlim := ht.comp hφ.tendsto_atTop
  refine ⟨⟨g, MapClusterPt.of_comp hlim hg.mapClusterPt⟩, ?_⟩
  have hzero : Tendsto (fun n => shift (ψ (φ n)) f 0) atTop (𝓝 (g 0)) :=
    (continuous_eval_const 0).continuousAt.tendsto.comp hg
  apply tendsto_nhds_unique hzero
  simpa [shift, Function.comp_def] using hψ.comp hφ.tendsto_atTop

/-- A converging scalar along the orbit has zero derivative on every limit
trajectory if its derivative is a continuous state observable. -/
theorem derivative_zero [LocallyCompactSpace X] (f : C(ℝ, X)) (F : C(X, ℝ))
    (p : ℝ → ℝ) (c : ℝ) (hp : Tendsto p atTop (𝓝 c))
    (h : ∀ᶠ t in atTop, HasDerivAt p (F (f t)) t)
    (g : limits f) (t : ℝ) : F (g.val t) = 0 := by
  obtain ⟨ψ, hψ, ht⟩ := MapClusterPt.exists_seq_tendsto g.property
  have hc (G : C(X, ℝ)) : Tendsto (fun n => G.comp (shift (ψ n) f)) atTop (𝓝 (G.comp g.val)) :=
    (continuous_const.compCM continuous_id).continuousAt.tendsto.comp hψ
  have hd := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hc F)
  refine HasDerivAt.unique (f := fun _ => c) ?_ (hasDerivAt_const t c)
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (s := Ioi (t - 1))
    (f := fun n s => p (ψ n + s)) (g := fun _ => c)
    (g' := fun s => F (g.val s)) (f' := fun n s => F (f (ψ n + s)))
    isOpen_Ioi hd.tendstoLocallyUniformlyOn _ _ (by simp)
  · obtain ⟨b, hb⟩ := eventually_atTop.1 h
    filter_upwards [ht.eventually (eventually_ge_atTop (b - (t - 1)))] with n hn s hs
    have he := hb (ψ n + s) (by have : t - 1 < s := hs; linarith)
    simpa only [mul_one] using! he.comp s ((hasDerivAt_id' s).const_add (ψ n))
  · exact fun s _ => hp.comp (tendsto_atTop_add_const_right _ s ht)

/-- Finite integrated energy forces a continuous observable to vanish everywhere
on every limiting trajectory. Only windows after a fixed time are needed. -/
theorem finite_energy_zero [LocallyCompactSpace X] (f : C(ℝ, X)) (F : C(X, ℝ))
    (a B : ℝ) (h : ∀ t, a ≤ t → (∫ s in a..t, F (f s) ^ 2) ≤ B)
    (g : limits f) (t : ℝ) : F (g.val t) = 0 := by
  let p := fun b => ∫ s in a..b, F (f s) ^ 2
  have hc : Continuous (fun s => F (f s) ^ 2) := by fun_prop
  have hd (s : ℝ) : HasDerivAt p (F (f s) ^ 2) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hm : Monotone p := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    exact sq_nonneg _
  have hb : BddAbove (range p) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact (hm (le_max_right a s)).trans (h _ (le_max_left a s))
  exact eq_zero_of_pow_eq_zero (derivative_zero f ⟨fun x => F x ^ 2, by fun_prop⟩
    p _ (tendsto_atTop_ciSup hm hb) (Eventually.of_forall hd) g t)

/-- Every accumulation point of a bounded forward solution lies on a
complete trajectory in the cluster set. Every observable with finite
tail energy vanishes identically along that trajectory. -/
theorem through_cluster {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (hc : Continuous F)
    (y : ℝ → Fin n → ℝ) (K : Set (Fin n → ℝ)) (hk : IsCompact K)
    (hy : ∀ t, 0 < t → y t ∈ K)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (F (y t) i) t) :
    ∀ w, MapClusterPt w atTop y →
    ∃ g : C(ℝ, Fin n → ℝ), g 0 = w ∧ (∀ t, MapClusterPt (g t) atTop y) ∧
      (∀ t i, HasDerivAt (fun s => g s i) (F (g t) i) t) ∧
      ∀ (G : C((Fin n → ℝ), ℝ)) (a B : ℝ), 1 ≤ a →
        (∀ t, a ≤ t → (∫ s in a..t, G (y s) ^ 2) ≤ B) → ∀ t, G (g t) = 0 := by
  intro w hw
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
  change ClusterPt w (map y atTop) at hw
  rw [← map_congr he] at hw
  obtain ⟨z,hz⟩ := lift_cluster f K hk (fun t => hy _ (hτ t)) L hl' w hw
  refine ⟨z.val,hz,?_,?_,?_⟩
  · intro t
    change ClusterPt (z.val t) (map y atTop)
    rw [← map_congr he]
    exact cluster f z t
  · intro t i
    let U : C((Fin n → ℝ), ℝ) := ⟨fun x => x i, continuous_apply _⟩
    let G : C((Fin n → ℝ), ℝ) := ⟨fun x => F x i, (continuous_apply i).comp hc⟩
    have hu : ∀ᶠ t in atTop, HasDerivAt (fun s => U (f s)) (G (f t)) t := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht'
      have hft : f t = y t := congrArg y (max_eq_right ht'.le)
      rw [hft]
      apply (hd t (one_pos.trans ht') i).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht'] with s hs
      exact congrArg (fun a => y a i) (max_eq_right (le_of_lt hs))
    exact equation f U G hu z t
  · intro G a B ha hb
    apply finite_energy_zero f G a B _ z
    intro t ht'
    refine le_trans (le_of_eq ?_) (hb t ht')
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht'] at hs
    have hfs : f s = y s := congrArg y (max_eq_right (ha.trans hs.1))
    exact congrArg (fun x => G x ^ 2) hfs

end LeanTheory.LimitPaths
