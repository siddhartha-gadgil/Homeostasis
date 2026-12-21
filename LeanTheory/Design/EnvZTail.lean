/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCluster
public import LeanTheory.Design.EnvZWindowUpper
public import LeanTheory.Theory.Stability.LimitDecay

/-! # Tail estimates and stationarity of every forward cluster point -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase
open Filter Set
open scoped Topology

/-- The release cap is strict at every cluster point. A positive source
also keeps free ADP-bound sensor uniformly away from zero on a tail. -/
theorem tail_cap (k : Fin 11 → ℝ) (m E R J : ℝ) (y : ℝ → Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hJ : 0 < J)
    (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t)
    (hj : ∀ᶠ t in atTop, J ≤ k 1 * y t 1 + (k 9 + k 10) * poolX (y t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, δ ≤ y t 0 ∧
      k 0 * y t 0 ≤ (k 1 + (k 9 + k 10)) * E := by
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + R)
  have hK : IsCompact K := isCompact_Icc
  have he : ∀ᶠ t in atTop, y t ∈ K :=
    (eventually_gt_atTop 0).mono fun t ht => species_bound E R _ (hy t ht) (hn t ht)
  let S := {w | MapClusterPt w atTop y}
  have hs : S ⊆ K := fun _ hw => hK.isClosed.mem_of_mapClusterPt hw he
  have hc : IsCompact S := hK.of_isClosed_subset isClosed_setOfPred_clusterPt hs
  obtain ⟨w,_,hw⟩ := hK.exists_mapClusterPt_of_frequently he.frequently
  have hne : S.Nonempty := ⟨w,hw⟩
  have hv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity, envz_field, Fin.isValue] <;> fun_prop
  have lift := LimitPaths.through_cluster _ hv y K hK
    (fun t ht => species_bound E R _ (hy t ht) (hn t ht)) hd
  have pos (x) (hx : x ∈ S) : 0 < x 0 := by
    obtain ⟨g,hg,hcl,hg',_⟩ := lift x hx
    by_contra! h
    have hz := le_antisymm h ((hs hx).1 0)
    have hmin : IsLocalMin (fun t => g t 0) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg,hz]
      exact (hs (hcl t)).1 0
    have heq := hmin.hasDerivAt_eq_zero (hg' 0 0)
    have src : IsClosed {z : Fin 8 → ℝ | J ≤ k 1 * z 1 + (k 9 + k 10) * poolX z} :=
      isClosed_le continuous_const (by unfold poolX; fun_prop)
    have hj' : J ≤ k 1 * x 1 + (k 9 + k 10) * poolX x := src.mem_of_mapClusterPt hx hj
    simp only [hg, velocity, envz_field, Matrix.cons_val_zero, poolX, hz] at heq hj'
    linarith
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hne (continuous_apply 0).continuousOn
  obtain ⟨v,hv',hmax⟩ := hc.exists_isMaxOn hne (continuous_apply 0).continuousOn
  obtain ⟨g,hg,hcl,hg',_⟩ := lift v hv'
  have ha : IsLocalMax (fun t => g t 0) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmax (hcl t)
  have heq := ha.hasDerivAt_eq_zero (hg' 0 0)
  have hcons : envzCons v = ![E,R] :=
    (isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const).mem_of_mapClusterPt
      hv' ((eventually_gt_atTop 0).mono hy)
  have hsum : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun hcons 0
  have hvn (i : Fin 8) : 0 ≤ v i := (hs hv').1 i
  have hcap : k 0 * v 0 < (k 1 + (k 9 + k 10)) * E := by
    simp only [hg, velocity, envz_field, Matrix.cons_val_zero] at heq
    have hp := pos v hv'
    have hz : v 1 < E := by linarith [hvn 2,hvn 3,hvn 5,hvn 7]
    have hr : v 7 < E := by linarith [hvn 1,hvn 2,hvn 3,hvn 5]
    linarith only [heq, mul_lt_mul_of_pos_left hz (hk 1),
      mul_lt_mul_of_pos_left hr (add_pos (hk 9) (hk 10)),
      mul_nonneg (mul_nonneg (hk 8).le hp.le) (hvn 6), mul_nonneg hm hp.le]
  refine ⟨u 0 / 2, half_pos (pos u hu), ?_⟩
  by_contra h
  have bad : IsClosed {z : Fin 8 → ℝ | z 0 ≤ u 0 / 2 ∨
      (k 1 + (k 9 + k 10)) * E ≤ k 0 * z 0} :=
    (isClosed_le (continuous_apply _) continuous_const).union
      (isClosed_le continuous_const (continuous_const.mul (continuous_apply 0)))
  obtain ⟨x,⟨_,hx⟩,hxc⟩ := (hK.inter_right bad).exists_mapClusterPt_of_frequently
    (f := y) (l := atTop) (by
      apply Frequently.and_eventually (show ∃ᶠ t in atTop, ¬ _ from not_eventually.mp h) he |>.mono
      intro t ht
      exact ⟨ht.2, by simp only [mem_ofPred_eq]; grind⟩)
  have h₁ : u 0 ≤ x 0 := hmin hxc
  have h₂ : x 0 ≤ v 0 := hmax hxc
  rcases hx with h | h
  · linarith [pos u hu]
  · linarith [mul_le_mul_of_nonneg_left h₂ (hk 0).le]

/-- Every cluster point is stationary in the rare-capture neighborhood. -/
theorem all_clusters_steady (p : Rates) (r E₀ K₀ X₀ : ℝ)
    (hc : 0 < p 0) (hd : 0 < p 1) (hf : 0 < p 2) (hg : 0 < p 3)
    (hv : 0 < p 4) (hu : 0 < p 5) (hj : 0 < p 6) (ho : 0 ≤ p 7) (hr : 0 ≤ r)
    (hρ : p 8 = p 7 * r) (hb : p 9 = 0) (hm : p 10 = 0) (hK : 0 < K₀) (hX : 0 < X₀) :
    ∃ U ∈ 𝓝 (((p, r, 0, E₀, K₀, 0), X₀) : Regime × ℝ),
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y : ℝ → Fin 8 → ℝ),
      (∀ i, 0 < k i) → 0 ≤ m → 0 < E →
      (∀ t, 0 < t → envzCons (y t) = ![E, R]) → (∀ t, 0 < t → ∀ i, 0 ≤ y t i) →
      (∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t) →
      (∀ᶠ t in atTop, (regime k m E (y t), poolX (y t)) ∈ U) →
      ∀ w, MapClusterPt w atTop y → Growth.Steady k m E R w ∧
        envzCons w = ![E,R] ∧ (∀ i, 0 ≤ w i) ∧ 0 < w 0 := by
  let J := K₀ * X₀ / 2
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨V, hV, hex⟩ := window_energy.{0} p r E₀ K₀ J hc hd hf hg hv hu hj ho hr
    hρ hb hm hJ
  let s₀ : Regime × ℝ := ((p, r, 0, E₀, K₀, 0), X₀)
  have hh : ∀ᶠ s in 𝓝 s₀, s.1 ∈ V ∧ J < s.1.2.2.2.2.1 * s.2 := by
    apply Filter.Eventually.and (continuous_fst.continuousAt.preimage_mem_nhds hV)
    apply (isOpen_lt continuous_const (by fun_prop)).mem_nhds
    exact half_lt_self (mul_pos hK hX)
  obtain ⟨U, hU, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset hh
  refine ⟨U, hU, ?_⟩
  intro k m E R y hk hmg hE hy hn hdy htail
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
  have hj' : ∀ᶠ t in atTop, J ≤ k 1 * y t 1 + (k 9 + k 10) * poolX (y t) := by
    filter_upwards [htail, eventually_gt_atTop 0] with t ht ht'
    have hx : J < (k 9 + k 10) * poolX (y t) := (hsub ht).2
    exact hx.le.trans (le_add_of_nonneg_left (mul_nonneg (hk 1).le (hn t ht' 1)))
  obtain ⟨δ,hδ,hcap⟩ := tail_cap k m E R J y hk hmg hJ hy hn hdy hj'
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + R)
  let S := K ∩ {w | envzCons w = ![E,R]} ∩
    {w : Fin 8 → ℝ | δ ≤ w 0} ∩ {w : Fin 8 → ℝ | k 0 * w 0 ≤ (k 1 + (k 9 + k 10)) * E} ∩
    {w | (regime k m E w, poolX w) ∈ U}
  have hs : IsCompact S := by
    apply IsCompact.inter_right _ (hclosed.preimage hcont)
    apply IsCompact.inter_right _ (isClosed_le (continuous_const.mul (continuous_apply 0))
      continuous_const)
    apply IsCompact.inter_right _ (isClosed_le continuous_const (continuous_apply 0))
    exact isCompact_Icc.inter_right
      (isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const)
  have he : ∀ᶠ t in atTop, y t ∈ S := by
    filter_upwards [htail,hcap,eventually_gt_atTop 0] with t ht hc' ht'
    exact ⟨⟨⟨⟨species_bound E R _ (hy t ht') (hn t ht'),hy t ht'⟩,hc'.1⟩,hc'.2⟩,ht⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  have ha₁ := (ha a le_rfl).2
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let _ : Nonempty S := ⟨⟨y a,(ha a le_rfl).1⟩⟩
  let u : C(S, Fin 8 → ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have hnn (z : S) (i : Fin 8) : 0 ≤ u z i := z.property.1.1.1.1.1 i
  have hsrc (z : S) : J ≤ k 1 * u z 1 + (k 9 + k 10) * poolX (u z) := by
    have hx : J < (k 9 + k 10) * poolX (u z) := (hsub z.property.2).2
    exact hx.le.trans (le_add_of_nonneg_left (mul_nonneg (hk 1).le (hnn z 1)))
  obtain ⟨B,H⟩ := hex k m E R u hk hmg hE (fun z => z.property.1.1.1.2)
    hnn (fun z => hδ.trans_le z.property.1.1.2) hsrc
    (fun z => (hsub z.property.2).1) (fun z => z.property.1.2)
  let τ := fun s : ℝ => max a s
  have ht (s : ℝ) : 0 < τ s := one_pos.trans_le (ha₁.trans (le_max_left _ _))
  have cy : Continuous (y ∘ τ) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (hasDerivAt_pi.mpr (hdy _ (ht s))).continuousAt.comp
      (show Continuous τ by unfold τ; fun_prop).continuousAt
  let γ : C(ℝ, S) := ⟨fun t => ⟨y (τ t),(ha _ (le_max_left _ _)).1⟩,
    cy.subtype_mk _⟩
  have eq (s : ℝ) (h : a ≤ s) : u (γ s) = y s := congrArg y (max_eq_right h)
  have hd' (b t : ℝ) (ht' : t ∈ Ioo a b) (i : Fin 8) :
      HasDerivAt (fun s => u (γ s) i) (velocity k m E R (u (γ t)) i) t := by
    rw [eq _ ht'.1.le]
    apply (hdy t (one_pos.trans_le (ha₁.trans ht'.1.le)) i).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht'.1] with s hs'
    exact congrFun (eq s (le_of_lt hs')) i
  intro w hw
  have hw' := hs.isClosed.mem_of_mapClusterPt hw he
  refine ⟨?_, hw'.1.1.1.2, hw'.1.1.1.1.1, hδ.trans_le hw'.1.1.2⟩
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity, envz_field, Fin.isValue] <;> fun_prop
  obtain ⟨g,hg,_,hdg,hzero⟩ := LimitPaths.through_cluster _ cv y K isCompact_Icc
    (fun t ht => species_bound E R _ (hy t ht) (hn t ht)) hdy w hw
  let θ := k 10 / k 0 - p 8
  have hz (i : Fin 5) (t : ℝ) : group θ (velocity k m E R (g t)) i = 0 := by
    let G : C((Fin 8 → ℝ), ℝ) := ⟨fun x => group θ (velocity k m E R x) i, by
      fin_cases i <;> simp only [group, Fin.isValue, Fin.reduceFinMk] <;> fun_prop⟩
    apply hzero G a B ha₁ _ t
    intro b hab
    refine le_trans (le_of_eq ?_) (H γ a b hab (hd' b) i)
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le hab] at hs'
    exact congrArg (fun x => G x ^ 2) (eq s hs'.1).symm
  apply stationary k m E R θ w (hk 0).ne' hw'.1.1.1.2
  · intro i
    simpa only [hg] using hz i 0
  have hd₀ := signal_derivatives k m θ g _ 0 (hdg 0) 0
  have hconst : (fun t => signals k m θ (g t) 0) = fun _ => (0 : ℝ) := by
    funext t
    rw [← grouped_velocity k m θ E R]
    exact hz 0 t
  rw [hconst,hg] at hd₀
  exact hd₀.unique (hasDerivAt_const _ _)

end LeanTheory.CRN.Design.Phase
