/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZExclusion
public import LeanTheory.Theory.Stability.LimitPaths

/-! # Steady accumulation points for forward EnvZ trajectories -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open Filter Set
open scoped Topology

/-- Species bounded by the sum of the prescribed totals. -/
theorem species_bound (E R : ℝ) (y : Fin 8 → ℝ) (hy : envzCons y = ![E, R])
    (hn : ∀ i, 0 ≤ y i) : y ∈ Icc 0 (fun _ => E + R) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun hy 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun hy 1
  refine ⟨hn, fun i => ?_⟩
  change y i ≤ E + R
  have h : ∀ i : Fin 8, y i ≤ E + R := by
    simp only [Fin.forall_fin_succ]
    norm_num
    repeat' apply And.intro
    all_goals linarith [hn 0, hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, hn 7]
  exact h i

/-- A bounded forward realization has a nonempty compact flow of limiting
solutions in the same class, lying entirely in its forward cluster set. -/
theorem limit_flow (k : Fin 11 → ℝ) (m E R : ℝ) (y : ℝ → Fin 8 → ℝ)
    (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z)
      (φ : C(ℝ × Z, Z)) (u : C(Z, Fin 8 → ℝ)), (∀ z, φ (0, z) = z) ∧
      (∀ t s z, φ (t + s, z) = φ (t, φ (s, z))) ∧
      (∀ z, MapClusterPt (u z) atTop y) ∧
      (∀ z, envzCons (u z) = ![E, R]) ∧ (∀ z i, 0 ≤ u z i) ∧
      ∀ z t i, HasDerivAt (fun s => u (φ (s, z)) i) (velocity k m E R (u (φ (t, z))) i) t := by
  have hc : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity, envz_field, Fin.isValue] <;> fun_prop
  obtain ⟨Z, hz, hcomp, hne, φ, u, h₀, hadd, hcl, hdy⟩ := LimitPaths.forward _ hc y _
    (isCompact_Icc (a := 0) (b := fun _ => E + R))
    (fun t ht => species_bound E R _ (hy t ht) (hn t ht)) hd
  refine ⟨Z, hz, hcomp, hne, φ, u, h₀, hadd, hcl, fun z => ?_, fun z i => ?_, hdy⟩
  · have he : IsClosed {x | envzCons x = ![E, R]} :=
      isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const
    exact he.mem_of_mapClusterPt (hcl z) ((eventually_gt_atTop 0).mono hy)
  · have he : IsClosed {x : Fin 8 → ℝ | 0 ≤ x i} :=
      isClosed_le continuous_const (continuous_apply _)
    exact he.mem_of_mapClusterPt (hcl z) ((eventually_gt_atTop 0).mono (fun t ht => hn t ht i))


/-- When the tail remains near a saturated rare-capture limit with positive
removal source, a steady state is a forward cluster point. This theorem
assumes only a single forward solution on the prescribed totals. -/
theorem steady_cluster (p : Rates) (r E₀ K₀ X₀ : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) (hK : 0 < K₀) (hX : 0 < X₀) :
    ∃ U ∈ 𝓝 (((p, r, 0, E₀, K₀, 0), X₀) : Regime × ℝ),
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y : ℝ → Fin 8 → ℝ),
      (∀ i, 0 < k i) → 0 ≤ m → 0 < E →
      (∀ t, 0 < t → envzCons (y t) = ![E, R]) → (∀ t, 0 < t → ∀ i, 0 ≤ y t i) →
      (∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t) →
      (∀ᶠ t in atTop, (regime k m E (y t), poolX (y t)) ∈ U) →
      ∃ w, Growth.Steady k m E R w ∧ envzCons w = ![E, R] ∧ (∀ i, 0 ≤ w i) ∧
        MapClusterPt w atTop y := by
  let J := K₀ * X₀ / 2
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨V, hV, hex⟩ := compact_exclusion.{0} p r E₀ K₀ J hc hd hf hg hv hu hj ho hr
    hρ hb hm hJ
  let s₀ : Regime × ℝ := ((p, r, 0, E₀, K₀, 0), X₀)
  have hh : ∀ᶠ s in 𝓝 s₀, s.1 ∈ V ∧ J < s.1.2.2.2.2.1 * s.2 := by
    apply Filter.Eventually.and (continuous_fst.continuousAt.preimage_mem_nhds hV)
    apply (isOpen_lt continuous_const (by fun_prop)).mem_nhds
    exact half_lt_self (mul_pos hK hX)
  obtain ⟨U, hU, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset hh
  refine ⟨U, hU, ?_⟩
  intro k m E R y hk hmg hE hy hn hdy htail
  obtain ⟨Z, _, _, _, φ, u, h₀, hadd, hcl, he, hnn, hu'⟩ := limit_flow k m E R y hy hn hdy
  have hcont : Continuous (fun w => (regime k m E w, poolX w)) := by
    apply Continuous.prodMk
    · unfold regime
      have hcf : Continuous (coefficients k m) := by
        apply continuous_pi
        intro i
        fin_cases i <;> simp only [coefficients, Fin.isValue] <;> fun_prop
      fun_prop
    · unfold poolX
      fun_prop
  have hdata (z : Z) : (regime k m E (u z), poolX (u z)) ∈ U :=
    (hclosed.preimage hcont).mem_of_mapClusterPt (hcl z) htail
  have hsrc (z : Z) : J ≤ k 1 * u z 1 + (k 9 + k 10) * poolX (u z) := by
    have hx : J < (k 9 + k 10) * poolX (u z) := (hsub (hdata z)).2
    exact hx.le.trans (le_add_of_nonneg_left (mul_nonneg (hk 1).le (hnn z 1)))
  have ha (z : Z) : 0 < u z 0 := by
    by_contra! hneg
    have hz := le_antisymm hneg (hnn z 0)
    have hmin : IsLocalMin (fun s => u (φ (s, z)) 0) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [h₀, hz]
      exact hnn _ _
    have hv₀ := hmin.hasDerivAt_eq_zero (hu' z 0 0)
    have hs := hsrc z
    simp only [h₀, velocity, envz_field, Matrix.cons_val_zero, poolX, hz] at hv₀ hs
    linarith
  obtain ⟨z, hz⟩ := hex φ h₀ hadd k m E R u hk hmg hE he hnn ha hsrc
    (fun w => (hsub (hdata w)).1) hu'
  exact ⟨u z, hz, he z, hnn z, hcl z⟩

end LeanTheory.CRN.Design.Phase
