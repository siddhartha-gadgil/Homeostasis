/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZMeasured

/-! # Relaxation of the protein totals under dilution -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter Phase
open scoped Topology


/-- Balanced replacement decouples the two totals from all internal fluxes.
The integration constant is determined at time one so no regularity at
time zero is required. -/
theorem relaxation (k : Fin 11 → ℝ) (m E R : ℝ) (y : ℝ → Fin 8 → ℝ)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t)
    (i : Fin 2) :
    ∃ C : ℝ, ∀ t, 0 < t → envzCons (y t) i = ![E, R] i + C * Real.exp (-(m * t)) := by
  let f := fun t => envzCons (y t) i - ![E, R] i
  have df (t : ℝ) (ht : 0 < t) : HasDerivAt f (-m * f t) t := by
    have hv : envzCons (velocity k m E R (y t)) i = -m * f t := by
      fin_cases i <;> simp [f,envzCons,velocity,envz_field] <;> ring
    rw [← hv]
    unfold f
    apply HasDerivAt.sub_const
    fin_cases i
    · exact (((((hd t ht 0).add (hd t ht 1)).add (hd t ht 2)).add (hd t ht 3)).add
        (hd t ht 5)).add (hd t ht 7)
    · exact (((hd t ht 4).add (hd t ht 5)).add (hd t ht 6)).add (hd t ht 7)
  let g := fun t => f t * Real.exp (m * t)
  have dg (t : ℝ) (ht : 0 < t) : HasDerivAt g 0 t := by
    convert (df t ht).mul (((hasDerivAt_id' t).const_mul m).exp) using 1
    ring
  refine ⟨g 1,fun t ht => ?_⟩
  have eq : g t = g 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (dg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (dg s hs).deriv) ht one_pos
  rw [← eq,Real.exp_neg,← sub_eq_iff_eq_add']
  exact (mul_inv_cancel_right₀ (Real.exp_pos _).ne' (f t)).symm


/-- Positive dilution gives a compact bounding box and pins the totals
of every accumulation point, even for off-target initial totals. -/
theorem relaxed_box (k : Fin 11 → ℝ) (m E R : ℝ) (hm : 0 < m) (y : ℝ → Fin 8 → ℝ)
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t) :
    (∃ M : ℝ, ∀ t, 0 < t → y t ∈ Icc 0 (fun _ => M)) ∧
      ∀ z, MapClusterPt z atTop y → envzCons z = ![E, R] ∧ ∀ i, 0 ≤ z i := by
  choose C hC using relaxation k m E R y hd
  constructor
  · refine ⟨E + |C 0| + (R + |C 1|), fun t ht => ?_⟩
    have le (i : Fin 2) : envzCons (y t) i ≤ ![E, R] i + |C i| := by
      rw [hC i t ht]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hm ht).le))))
    have ht' : envzCons (y t) = ![envzCons (y t) 0, envzCons (y t) 1] := by
      funext i; fin_cases i <;> rfl
    exact ⟨hn t ht, fun i => ((species_bound _ _ _ ht' (hn t ht)).2 i).trans
      (add_le_add (le 0) (le 1))⟩
  intro z hz
  obtain ⟨ψ,hψ,hψ'⟩ := hz.exists_seq_tendsto
  refine ⟨?_,fun i => ge_of_tendsto ((tendsto_pi_nhds.mp hψ) i)
    ((hψ'.eventually (eventually_gt_atTop 0)).mono fun _ h => hn _ h i)⟩
  have hc : Continuous envzCons := envzCons.continuous_of_finiteDimensional
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hψ)
  apply tendsto_pi_nhds.mpr
  intro i
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hψ'.const_mul_atTop hm)
  have hl := (hlim.const_mul (C i)).const_add (![E, R] i)
  rw [mul_zero,add_zero] at hl
  exact hl.congr' ((hψ'.eventually (eventually_gt_atTop 0)).mono fun _ ht => (hC i _ ht).symm)


/-- A bounded two-sided solution in a closed class with global forward
attraction returns arbitrarily close to the attractor in its past.
Reverse time twice to produce a forward orbit inside the alpha-limit set. -/
theorem past_return {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (hc : Continuous F)
    (K : Set (Fin n → ℝ)) (hk : IsCompact K) (x : Fin n → ℝ)
    (ha : ∀ g : ℝ → Fin n → ℝ, (∀ t, g t ∈ K) →
      (∀ t i, HasDerivAt (fun s => g s i) (F (g t) i) t) → Tendsto g atTop (𝓝 x))
    (g : ℝ → Fin n → ℝ) (hg : ∀ t, g t ∈ K)
    (hd : ∀ t i, HasDerivAt (fun s => g s i) (F (g t) i) t) :
    MapClusterPt x atBot g := by
  let r := fun t : ℝ => g (-t)
  have hr (t : ℝ) (_ : 0 < t) (i : Fin n) :
      HasDerivAt (fun s => r s i) ((-F) (r t) i) t := by
    simpa [r,Function.comp_def] using (hd (-t) i).comp t (hasDerivAt_id' t).neg
  obtain ⟨w,_,hw⟩ := hk.exists_mapClusterPt_of_frequently (l := atTop) (f := r)
    (Eventually.of_forall fun t => hg (-t)).frequently
  obtain ⟨u,_,hu,hdu,_⟩ := LimitPaths.through_cluster (-F) hc.neg r K hk
    (fun t _ => hg (-t)) hr w hw
  have hv := ha (fun t => u (-t))
    (fun t => hk.isClosed.mem_of_mapClusterPt (hu (-t)) (Eventually.of_forall fun s => hg (-s)))
    (by
      intro t i
      simpa [Function.comp_def] using (hdu (-t) i).comp t (hasDerivAt_id' t).neg)
  have hcl : IsClosed {z | MapClusterPt z atBot g} := isClosed_setOfPred_clusterPt
  exact hcl.mem_of_tendsto hv (Eventually.of_forall fun t =>
    MapClusterPt.of_comp tendsto_neg_atTop_atBot (hu (-t)))

/-- With positive dilution the measured inequalities force repeated
approach to the equilibrium from arbitrary initial protein totals.
Every cluster point lies on a complete orbit that converges in forward
time and has the equilibrium in its alpha-limit set. -/
theorem measured_return (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5)
    (y : ℝ → Fin 8 → ℝ)
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t) :
    MapClusterPt x atTop y ∧ ∀ z, MapClusterPt z atTop y →
      ∃ g : C(ℝ, Fin 8 → ℝ), g 0 = z ∧ (∀ t, MapClusterPt (g t) atTop y) ∧
        (∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t) ∧
        Tendsto g atTop (𝓝 x) ∧ MapClusterPt x atBot g := by
  obtain ⟨⟨M,hM⟩,ht⟩ := relaxed_box k m E R hm y hn hd
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  let S := {z | MapClusterPt z atTop y}
  have hS : IsClosed S := isClosed_setOfPred_clusterPt
  have hm' : ∀ᶠ t in atTop, y t ∈ K := (eventually_gt_atTop 0).mono hM
  have hc : IsCompact S := hK.of_isClosed_subset hS
    (fun _ hz => hK.isClosed.mem_of_mapClusterPt hz hm')
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  have lift := LimitPaths.through_cluster _ cv y K hK hM hd
  have ha (g : ℝ → Fin 8 → ℝ) (hg : ∀ t, g t ∈ S)
      (hg' : ∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t) :
      Tendsto g atTop (𝓝 x) :=
    measured_convergence k m E R f x hk hm.le hE hx tx hR hf hf₀ hf₁ hcomp g
      (fun t _ => (ht _ (hg t)).1) (fun t _ => (ht _ (hg t)).2)
      (fun t _ => hg' t) (fun e => (hm.ne' e).elim)
  constructor
  · obtain ⟨z,_,hz⟩ := hK.exists_mapClusterPt_of_frequently hm'.frequently
    obtain ⟨g,_,hg,hg',_⟩ := lift z hz
    exact hS.mem_of_tendsto (ha g hg hg') (Eventually.of_forall hg)
  intro z hz
  obtain ⟨g,hz',hg,hg',_⟩ := lift z hz
  exact ⟨g,hz',hg,hg',ha g hg hg',past_return _ cv S hc x ha g hg hg'⟩

end LeanTheory.CRN.Design.Sensor
