/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Stability.LimitDecay

/-! # The joint omega-limit set of a bounded family of forward solutions -/

@[expose] public section
noncomputable section
namespace LeanTheory.LimitPaths

open Filter Set
open scoped Topology NNReal

/-- Time escapes to infinity with no constraint on the trajectory label. -/
def late (ι : Type*) : Filter (ι × ℝ) := comap Prod.snd atTop

/-- Every joint limit point is on a complete trajectory within the joint
limit set, even if the labels of the converging sequence vary. -/
theorem family_lift {n : ℕ} {ι : Type*} (F : (Fin n → ℝ) → Fin n → ℝ) (hc : Continuous F)
    (y : ι → ℝ → Fin n → ℝ) (K : Set (Fin n → ℝ)) (hk : IsCompact K)
    (hy : ∀ i t, 0 ≤ t → y i t ∈ K)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (y i) (F (y i t)) t)
    (w : Fin n → ℝ) (hw : MapClusterPt w (late ι) (Function.uncurry y)) :
    ∃ g : C(ℝ, Fin n → ℝ), g 0 = w ∧
      (∀ t, MapClusterPt (g t) (late ι) (Function.uncurry y)) ∧
      ∀ t i, HasDerivAt (fun s => g s i) (F (g t) i) t := by
  unfold late at hw
  obtain ⟨ψ,hψ,ht⟩ := hw.exists_seq_tendsto
  have ht' := tendsto_comap_iff.mp ht
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC _ (hy (ψ 0).1 0 le_rfl))⟩
  let τ := fun t : ℝ => max 0 t
  have hτ (t : ℝ) : 0 ≤ τ t := le_max_left _ _
  have hL (i : ι) : LipschitzWith L (y i ∘ τ) := by
    have hl : LipschitzOnWith L (y i) (Ici 0) :=
      (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t => F (y i t)) (fun t h => (hd i t h).hasDerivWithinAt)
        (fun t h => hC _ (hy i t h))
    have h : LipschitzWith 1 τ := LipschitzWith.id.const_max 0
    intro s t
    exact (hl (hτ s) (hτ t)).trans (mul_le_mul_right (by simpa using h s t) _)
  let f := fun i => (⟨y i ∘ τ,(hL i).continuous⟩ : C(ℝ, Fin n → ℝ))
  let u := fun j => shift (ψ j).2 (f (ψ j).1)
  have hm (j : ℕ) : (∀ t, u j t ∈ K) ∧ LipschitzWith L (u j) := by
    refine ⟨fun t => hy _ _ (hτ _),lipschitzWith_iff_dist_le_mul.mpr fun s t => ?_⟩
    simpa only [dist_add_left] using! (hL (ψ j).1).dist_le_mul ((ψ j).2+s) ((ψ j).2+t)
  obtain ⟨g,_,φ,hφ,hg⟩ := (compact_paths K hk L).tendsto_subseq hm
  have hl := ht'.comp hφ.tendsto_atTop
  let p := fun j => ψ (φ j)
  have eval (t : ℝ) : Tendsto (fun j => y (p j).1 ((p j).2 + t)) atTop (𝓝 (g t)) := by
    have h := (continuous_eval_const t).continuousAt.tendsto.comp hg
    apply h.congr'
    filter_upwards [hl.eventually (eventually_ge_atTop (-t))] with j hj
    change -t ≤ (p j).2 at hj
    exact congrArg (y (p j).1) (max_eq_right (by linarith : 0 ≤ (p j).2 + t))
  refine ⟨g,?_,?_,?_⟩
  · apply tendsto_nhds_unique _ (hψ.comp hφ.tendsto_atTop)
    simpa only [add_zero] using! eval 0
  · intro t
    apply MapClusterPt.of_comp (φ := fun j => ((p j).1,(p j).2 + t)) _
      (eval t).mapClusterPt
    exact tendsto_comap_iff.mpr (tendsto_atTop_add_const_right _ _ hl)
  intro t i
  have hcomp (G : C((Fin n → ℝ), ℝ)) : Tendsto (fun j => G.comp (u (φ j)))
      atTop (𝓝 (G.comp g)) :=
    (continuous_const.compCM continuous_id).continuousAt.tendsto.comp hg
  let G : C((Fin n → ℝ), ℝ) := ⟨fun z => F z i,(continuous_apply i).comp hc⟩
  have hlim := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hcomp G)
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (s := Ioi (t - 1))
    (f := fun j s => u (φ j) s i) (g := fun s => g s i)
    (g' := fun s => F (g s) i) (f' := fun j s => F (u (φ j) s) i)
    isOpen_Ioi hlim.tendstoLocallyUniformlyOn ?_ ?_ (by simp)
  · filter_upwards [hl.eventually (eventually_ge_atTop (1-t))] with j hj s hs
    change 1-t ≤ (p j).2 at hj
    change t-1 < s at hs
    have he (r : ℝ) (hr : t-1 < r) : u (φ j) r = y (p j).1 ((p j).2+r) :=
      congrArg (y (p j).1) (max_eq_right (by linarith : 0 ≤ (p j).2+r))
    rw [he s hs]
    have der := (hasDerivAt_pi.mp (hd (p j).1 ((p j).2+s) (by linarith)) i).comp s
      ((hasDerivAt_id' s).const_add (p j).2)
    rw [mul_one] at der
    apply der.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with r hr
    exact congrFun (he r hr) i
  · exact fun s _ => (continuous_eval_const s).continuousAt.tendsto.comp
      (hcomp ⟨fun z => z i,continuous_apply i⟩)

end LeanTheory.LimitPaths
