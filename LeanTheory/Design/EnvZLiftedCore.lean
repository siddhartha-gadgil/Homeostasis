/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSaturatedGlobal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Lifting complete trajectories by a scalar filter -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Lifted

open Phase Sensor Filters Damping Set MeasureTheory Filter LimitPaths
open scoped Topology NNReal

/-- A bounded trajectory of a scalar filter driven from the infinite past. -/
theorem past_filter {m C : ℝ} (hm : 0 < m) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ t, |f t| ≤ C) :
    ∃ e : ℝ → ℝ, (∀ t, |e t| ≤ C / m) ∧ ∀ t, HasDerivAt e (f t - m * e t) t := by
  let g := fun t => Real.exp (m * t) * f t
  have hg : Continuous g := by unfold g; fun_prop
  have bound (t : ℝ) : ‖g t‖ ≤ Real.exp (m * t) * C := by
    rw [Real.norm_eq_abs,show g t = Real.exp (m*t) * f t from rfl,
      abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le
  have hi (t : ℝ) : IntegrableOn g (Iic t) := by
    apply ((integrableOn_exp_mul_Iic hm t).mul_const C).mono' hg.aestronglyMeasurable
    exact Eventually.of_forall bound
  let F := fun t => ∫ s in Iic t, g s
  have hd (t : ℝ) : HasDerivAt F (g t) t := by
    have he : F = fun x => (∫ s in (0 : ℝ)..x, g s) + F 0 := by
      ext x
      exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi x))
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).add_const _
  refine ⟨fun t => Real.exp (-(m*t)) * F t,?_,?_⟩
  · intro t
    have hF : |F t| ≤ Real.exp (m*t) / m * C := by
      rw [← Real.norm_eq_abs,← integral_exp_mul_Iic hm,← integral_mul_const]
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hi t).norm
        ((integrableOn_exp_mul_Iic hm t).mul_const C) bound)
    rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg]
    apply (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (Real.exp (m*t))⁻¹)).trans_eq
    field_simp
  · intro t
    have h := (((hasDerivAt_id' t).const_mul m).neg.exp).mul (hd t)
    convert h using 1
    unfold g
    simp only [Pi.neg_apply]
    rw [Real.exp_neg]
    field_simp
    ring


/-- Every point of a compact orbit closure lies on a complete trajectory
in that closure. No uniqueness of solutions is assumed. -/
theorem complete_closure {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [LocallyCompactSpace X] {F : X → X} (hF : Continuous F) (f : ℝ → X)
    (hd : ∀ t, HasDerivAt f (F (f t)) t) (hc : IsCompact (closure (range f))) :
    ∀ x ∈ closure (range f), ∃ g : ℝ → X, g 0 = x ∧ (∀ t, g t ∈ closure (range f)) ∧
      ∀ t, HasDerivAt g (F (g t)) t := by
  let K := closure (range f)
  have hk (t : ℝ) : f t ∈ K := subset_closure (mem_range_self t)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC _ (hk 0))⟩
  have hl : LipschitzWith L f := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact hC _ (hk t)
  let u : C(ℝ,X) := ⟨f,hl.continuous⟩
  have hs := compact_paths K hc L
  have ht (t : ℝ) : (∀ s, shift t u s ∈ K) ∧ LipschitzWith L (shift t u) := by
    refine ⟨fun s => hk _, lipschitzWith_iff_dist_le_mul.mpr fun s v => ?_⟩
    simpa only [dist_add_left] using! hl.dist_le_mul (t + s) (t + v)
  intro x hx
  obtain ⟨w,hw,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose ψ hψe using hw
  have hψ : Tendsto (f ∘ ψ) atTop (𝓝 x) := by rw [show f ∘ ψ = w from funext hψe]; exact hlim
  obtain ⟨g,hg,φ,hφ,hg'⟩ := hs.tendsto_subseq (fun i => ht (ψ i))
  have point (s : ℝ) : Tendsto (fun n => f (ψ (φ n) + s)) atTop (𝓝 (g s)) :=
    (continuous_eval_const s).continuousAt.tendsto.comp hg'
  refine ⟨g,?_,hg.1,?_⟩
  · exact tendsto_nhds_unique (by simpa using! point 0) (hψ.comp hφ.tendsto_atTop)
  intro t
  let V : C(X,X) := ⟨F,hF⟩
  have ht' : Tendsto (fun n => V.comp (shift (ψ (φ n)) u)) atTop (𝓝 (V.comp g)) :=
    (continuous_const.compCM continuous_id).continuousAt.tendsto.comp hg'
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht'
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (s := univ)
    (f := fun n s => f (ψ (φ n) + s)) (f' := fun n s => F (f (ψ (φ n) + s)))
    (g' := fun s => F (g s)) isOpen_univ h.tendstoLocallyUniformlyOn _
    (fun s _ => point s) (mem_univ t)
  filter_upwards with n s _
  simpa only [one_smul] using! (hd (ψ (φ n) + s)).scomp s
    ((hasDerivAt_id' s).const_add (ψ (φ n)))


abbrev Point := State × ℝ

def field (k : Fin 11 → ℝ) (m E R : ℝ) (y : State) (p : Point) : Point :=
  (velocity k m E R p.1,k 10 * (p.1 7 - y 7) - m * p.2)

structure Bundle (k : Fin 11 → ℝ) (m E R : ℝ) (y : State) (T : Set Point) : Prop where
  compact : IsCompact T
  base : Core k m E R (Prod.fst '' T)
  lift : ∀ p ∈ T, ∃ g : ℝ → Point, g 0 = p ∧ (∀ t, g t ∈ T) ∧
    ∀ t, HasDerivAt g (field k m E R y (g t)) t

variable {k : Fin 11 → ℝ} {m E R : ℝ} {S : Set State} {y : State}

/-- The projection of a compact lifted trajectory through a prescribed
point is itself a compact core containing that point. -/
theorem bundle_exists (hm : 0 < m) (y : State) (hS : Core k m E R S)
    {x : State} (hx : x ∈ S) :
    ∃ T, Bundle k m E R y T ∧ x ∈ Prod.fst '' T := by
  obtain ⟨g,hg,hgS,hg'⟩ := hS.lift x hx
  let u := fun z : State => k 10 * (z 7 - y 7)
  have hu : Continuous u := by unfold u; fun_prop
  have hgc := continuous_iff_continuousAt.mpr (fun t => (hg' t).continuousAt)
  obtain ⟨C,hC⟩ := hS.compact.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨e,he,he'⟩ := past_filter hm (hu.comp hgc)
    (C := C) (fun t => (Real.norm_eq_abs _).symm.trans_le (hC _ (hgS t)))
  let f := fun t => (g t,e t)
  let T := closure (range f)
  have hsub : T ⊆ S ×ˢ Icc (-(C/m)) (C/m) := by
    apply closure_minimal _ (hS.compact.isClosed.prod isClosed_Icc)
    rintro _ ⟨t,rfl⟩
    exact ⟨hgS t,abs_le.mp (he t)⟩
  have hc : IsCompact T :=
    (hS.compact.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub
  have hv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  have hF : Continuous (field k m E R y) := by unfold field; fun_prop
  have hl := complete_closure hF f (fun t => (hg' t).prodMk (he' t)) hc
  have hf : Prod.fst '' T ⊆ S := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hsub hp).1
  refine ⟨T,⟨hc,⟨hc.image continuous_fst,fun z hz => hS.totals z (hf hz),
    fun z hz => hS.nonneg z (hf hz),?_⟩,hl⟩,f 0,subset_closure (mem_range_self _),hg⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨l,hl₀,hlT,hd⟩ := hl p hp
  exact ⟨fun t => (l t).1,congrArg Prod.fst hl₀,fun t => ⟨_,hlT t,rfl⟩,fun t => (hd t).fst⟩

end LeanTheory.CRN.Design.Critical.Lifted
