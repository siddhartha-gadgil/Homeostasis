/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZMeasured
public import LeanTheory.Theory.Stability.Forward

/-! # Global forward solutions and convergence from initial data -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter Phase
open scoped Topology

/-- Smoothness of the full mass action field including replacement. -/
theorem smooth_velocity (k : Fin 11 → ℝ) (m E R : ℝ) :
    ContDiff ℝ 1 (velocity k m E R) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> norm_num [velocity,envz_field] <;> fun_prop

/-- Each absent species has a nonnegative production rate. -/
theorem inward (k : Fin 11 → ℝ) (m E R : ℝ) (hk : ∀ i, 0 < k i)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (z : Fin 8 → ℝ) (hz : 0 ≤ z) (i : Fin 8) (hi : z i = 0) :
    0 ≤ velocity k m E R z i := by
  have hz' : ∀ j, 0 ≤ z j := hz
  simp only [Fin.forall_fin_succ] at hk hz'
  norm_num at hk hz'
  rcases hk with ⟨k₀,k₁,k₂,k₃,k₄,k₅,k₆,k₇,k₈,k₉,k₁₀⟩
  rcases hz' with ⟨z₀,z₁,z₂,z₃,z₄,z₅,z₆,z₇⟩
  fin_cases i <;> norm_num [velocity,envz_field] at hi ⊢ <;>
    simp only [hi,mul_zero,zero_mul,sub_zero] <;> positivity

/-- Exact relaxation on a finite interval, including zero dilution. -/
theorem finite_totals (k : Fin 11 → ℝ) (m E R : ℝ) (y : ℝ → Fin 8 → ℝ)
    (b : ℝ) (hb : 0 ≤ b)
    (hd : ∀ t ∈ Icc 0 b, HasDerivAt y (velocity k m E R (y t)) t) (i : Fin 2) :
    envzCons (y b) i = ![E, R] i +
      (envzCons (y 0) i - ![E, R] i) * Real.exp (-(m * b)) := by
  have hdy (t) (ht : t ∈ Icc 0 b) := hasDerivAt_pi.mp (hd t ht)
  let f := fun t => envzCons (y t) i - ![E, R] i
  have df (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt f (-m * f t) t := by
    have hv : envzCons (velocity k m E R (y t)) i = -m * f t := by
      fin_cases i <;> simp [f,envzCons,velocity,envz_field] <;> ring
    rw [← hv]
    unfold f
    apply HasDerivAt.sub_const
    fin_cases i
    · exact (((((hdy t ht 0).add (hdy t ht 1)).add (hdy t ht 2)).add (hdy t ht 3)).add
        (hdy t ht 5)).add (hdy t ht 7)
    · exact (((hdy t ht 4).add (hdy t ht 5)).add (hdy t ht 6)).add (hdy t ht 7)
  let g := fun t => f t * Real.exp (m * t)
  have dg (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt g 0 t := by
    convert (df t ht).mul (((hasDerivAt_id' t).const_mul m).exp) using 1
    ring
  have eq : g b = f 0 := by
    rcases hb.eq_or_lt with h|h
    · subst b; simp [g]
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h
      (fun r hr => (dg r hr).continuousAt.continuousWithinAt)
      (fun r hr => dg r (Ioo_subset_Icc_self hr))
    have hh := (div_eq_zero_iff.mp ht.symm).resolve_right (sub_ne_zero.mpr h.ne')
    simpa [g] using sub_eq_zero.mp hh
  rw [Real.exp_neg,← sub_eq_iff_eq_add']
  change f b = f 0 * _
  rw [← eq]
  exact (mul_inv_cancel_right₀ (Real.exp_pos _).ne' (f b)).symm


/-- For every nonnegative initial state the solution exists for all
future times, stays nonnegative, and is unique there. No competition
or abundance comparison is needed for well-posedness. -/
theorem initial_value (k : Fin 11 → ℝ) (m E R : ℝ) (hk : ∀ i, 0 < k i)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (z : Fin 8 → ℝ) (hz : 0 ≤ z) :
    ∃ y : ℝ → Fin 8 → ℝ, y 0 = z ∧
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) ∧
      (∀ t, 0 ≤ t → 0 ≤ y t) ∧
      ∀ u : ℝ → Fin 8 → ℝ, u 0 = z →
        (∀ t, 0 ≤ t → HasDerivAt u (velocity k m E R (u t)) t) → EqOn u y (Ici 0) := by
  have hf := smooth_velocity k m E R
  have face := inward k m E R hk hm he hr
  let A := fun i => ![E, R] i + |envzCons z i - ![E, R] i|
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => A 0 + A 1)
  have box (w : Fin 8 → ℝ) (hw : 0 ≤ w) (ha : ∀ i, envzCons w i ≤ A i) : w ∈ K := by
    have h : envzCons w = ![envzCons w 0, envzCons w 1] := by funext i; fin_cases i <;> rfl
    exact ⟨hw,fun i => ((species_bound _ _ _ h hw).2 i).trans (add_le_add (ha 0) (ha 1))⟩
  have hz' : z ∈ K := box z hz fun i => by
    unfold A
    linarith [le_abs_self (envzCons z i - ![E,R] i)]
  have hbound (y : ℝ → Fin 8 → ℝ) (hy : y 0 = z) (b : ℝ) (hb : 0 ≤ b)
      (hd : ∀ t ∈ Icc 0 b, HasDerivAt y (velocity k m E R (y t)) t) : y b ∈ K := by
    apply box _ (Forward.nonnegative hf face y (hy.symm ▸ hz) b hb hd)
    intro i
    rw [finite_totals k m E R y b hb hd i,hy]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hb)))))
  obtain ⟨y,hy,hd,hu⟩ := Forward.continuation hf z K isCompact_Icc hz' hbound
  exact ⟨y,hy,hd,fun t ht => (hbound y hy t ht fun s hs => hd s hs.1).1,hu⟩


/-- Global attraction from initial data under the abundance, phosphorylation
and kinetic hypotheses. Only at zero dilution do the starting totals and
the fully phosphorylated boundary exception enter. -/
theorem measured_initial (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
    (z : Fin 8 → ℝ) (hz : 0 ≤ z)
    (hclosed : m = 0 → envzCons z = ![E, R] ∧ (z 6 < R ∨ z 3 < E)) :
    ∃ y : ℝ → Fin 8 → ℝ, y 0 = z ∧
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) ∧
      (∀ t, 0 ≤ t → 0 ≤ y t) ∧ Tendsto y atTop (𝓝 x) ∧
      ∀ u : ℝ → Fin 8 → ℝ, u 0 = z →
        (∀ t, 0 ≤ t → HasDerivAt u (velocity k m E R (u t)) t) → EqOn u y (Ici 0) := by
  obtain ⟨y,hy,hd,hn,hu⟩ := initial_value k m E R hk hm hE (by linarith) z hz
  refine ⟨y,hy,hd,hn,?_,hu⟩
  apply measured_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ hcomp y _
    (fun t ht => hn t ht.le) (fun t ht => hasDerivAt_pi.mp (hd t ht.le))
  · intro hm'
    have hc (i : Fin 8) : ContinuousAt (fun s => y s i) 0 :=
      (hasDerivAt_pi.mp (hd 0 le_rfl) i).continuousAt
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t 6 < R ∨ y t 3 < E := by
      apply eventually_nhdsWithin_of_eventually_nhds
      rcases (hclosed hm').2 with h|h
      · exact ((hc 6).eventually (gt_mem_nhds (show y 0 6 < R by rwa [hy]))).mono
          fun _ ht => Or.inl ht
      · exact ((hc 3).eventually (gt_mem_nhds (show y 0 3 < E by rwa [hy]))).mono
          fun _ ht => Or.inr ht
    exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and he).exists
  · intro hm' t ht
    funext i
    rw [finite_totals k m E R y t ht.le (fun s hs => hd s hs.1) i,hy,(hclosed hm').1]
    simp

end LeanTheory.CRN.Design.Sensor
