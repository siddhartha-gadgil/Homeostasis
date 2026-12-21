/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSmallGain

/-! # Global convergence from a sensor gain test -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter Phase
open scoped Topology

/-- Vanishing sensor deviations on a complete solution determine both
free regulator concentrations via the removal flux and the total. -/
theorem reconstruct (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k m E R x)
    (tx : envzCons x = ![E, R]) (g : ℝ → Fin 8 → ℝ) (tg : envzCons (g 0) = ![E, R])
    (hd : HasDerivAt (fun t => g t 7) (velocity k m E R (g 0) 7) 0)
    (h : ∀ i t, g t (index i) = x (index i)) : g 0 = x := by
  have h₀ : g 0 0 = x 0 := h 1 0
  have h₁ : g 0 1 = x 1 := h 0 0
  have h₂ : g 0 2 = x 2 := h 3 0
  have h₃ : g 0 3 = x 3 := h 4 0
  have h₅ : g 0 5 = x 5 := h 5 0
  have h₇ : ∀ t, g t 7 = x 7 := h 2
  rw [show (fun t => g t 7) = fun _ => x 7 from funext h₇] at hd
  have he := hd.unique (hasDerivAt_const _ _)
  have hs := hx.2 7
  norm_num [velocity,envz_field,h₀,h₇] at he hs
  have h₆ : g 0 6 = x 6 := by
    apply mul_left_cancel₀ (mul_pos (hk 8) (hx.1 0)).ne'
    linarith only [he,hs]
  have r₁ : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have r₂ : g 0 4 + g 0 5 + g 0 6 + g 0 7 = R := congrFun tg 1
  have h₄ : g 0 4 = x 4 := by linarith [h₇ 0]
  funext i
  fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

/-- A strict loop gain at the limiting pool bounds implies convergence.
Only the equilibrium, parameters and conserved totals enter the test. -/
theorem gain_tail (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (B : ℝ) (hB : Width l x E B)
    (hs : 1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1)
    (y : ℝ → Fin 8 → ℝ) (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hnn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hdy : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t)
    (hB₀ : 0 ≤ B) (hpool : ∀ z, MapClusterPt z atTop y →
      |z 6 - x 6| ≤ B + ρ * E ∧ |z 4 - x 4| ≤ B + E) :
    Tendsto y atTop (𝓝 x) := by
  let J := share ρ (x 7 / E)
  have slack : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1.011+r) * loopGain a b N J B E (B + ρ * E + r) (B + E + r) < 1 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hc : Continuous (fun r : ℝ =>
        (1.011+r) * loopGain a b N J B E (B + ρ * E + r) (B + E + r)) := by
      unfold loopGain
      fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hs)
  obtain ⟨r,hr,hgain⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
    self_mem_nhdsWithin).and slack).exists
  have hr' : 0 < r := hr
  let U := B + ρ * E + r
  let V := B + E + r
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + R)
  have hK : IsCompact K := isCompact_Icc
  have hmem : ∀ᶠ t in atTop, y t ∈ K :=
    (eventually_gt_atTop 0).mono fun t ht => species_bound E R _ (hy t ht) (hnn t ht)
  let S := K ∩ {w | envzCons w = ![E, R]} ∩
    {w : Fin 8 → ℝ | |w 6 - x 6| ≤ U ∧ |w 4 - x 4| ≤ V}
  have cont (i : Fin 8) : Continuous (fun z : Fin 8 → ℝ => |z i - x i|) := by fun_prop
  have hS : IsCompact S := by
    have ht : IsClosed {w : Fin 8 → ℝ | |w 6 - x 6| ≤ U ∧ |w 4 - x 4| ≤ V} :=
      (isClosed_le (cont 6) continuous_const).inter (isClosed_le (cont 4) continuous_const)
    apply IsCompact.inter_right _ ht
    exact hK.inter_right
      (isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const)
  have he : ∀ᶠ t in atTop, y t ∈ S := by
    have bad : IsClosed {z : Fin 8 → ℝ | U ≤ |z 6 - x 6| ∨ V ≤ |z 4 - x 4|} :=
      (isClosed_le continuous_const (cont 6)).union (isClosed_le continuous_const (cont 4))
    by_contra h
    obtain ⟨z,⟨_,hz⟩,hcl⟩ := (hK.inter_right bad).exists_mapClusterPt_of_frequently
      (f := y) (l := atTop) (by
        apply ((not_eventually.mp h).and_eventually (hmem.and (eventually_gt_atTop 0))).mono
        intro t ht
        refine ⟨ht.2.1,?_⟩
        have hbad : ¬ (|y t 6 - x 6| ≤ U ∧ |y t 4 - x 4| ≤ V) :=
          fun e => ht.1 ⟨⟨ht.2.1,hy t ht.2.2⟩,e⟩
        simp only [mem_ofPred_eq]
        grind)
    have hh := hpool z hcl
    unfold U V at hz
    rcases hz with h | h <;> linarith only [h,hh.1,hh.2,hr']
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  have htime := (ht₀ t₀ le_rfl).2
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let u : C(S, Fin 8 → ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨C,H⟩ := small_gain k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ u
    (fun z => z.property.1.2) a b N ha hb hn hN (1.011+r) B U V (by linarith)
    (by unfold U; positivity) (by unfold V; positivity) hB (fun z => z.property.2) hgain
  let τ := fun s : ℝ => max t₀ s
  have ht (s : ℝ) : 0 < τ s := one_pos.trans_le (htime.trans (le_max_left _ _))
  have cy : Continuous (y ∘ τ) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (hasDerivAt_pi.mpr (hdy _ (ht s))).continuousAt.comp
      (show Continuous τ by unfold τ; fun_prop).continuousAt
  let γ : C(ℝ, S) := ⟨fun t => ⟨y (τ t),(ht₀ _ (le_max_left _ _)).1⟩,cy.subtype_mk _⟩
  have eq (s : ℝ) (h : t₀ ≤ s) : u (γ s) = y s := congrArg y (max_eq_right h)
  have hd' (b t : ℝ) (ht' : t ∈ Ioo t₀ b) (i : Fin 8) :
      HasDerivAt (fun s => u (γ s) i) (velocity k m E R (u (γ t)) i) t := by
    rw [eq _ ht'.1.le]
    apply (hdy t (one_pos.trans_le (htime.trans ht'.1.le)) i).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht'.1] with s hs'
    exact congrFun (eq s (le_of_lt hs')) i
  apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
  intro w _ hw
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  obtain ⟨g,hg,_,hdg,hzero⟩ := LimitPaths.through_cluster _ cv y K hK
    (fun t ht => species_bound E R _ (hy t ht) (hnn t ht)) hdy w hw
  have tw : envzCons w = ![E, R] := (hS.isClosed.mem_of_mapClusterPt hw he).1.2
  rw [← hg] at tw ⊢
  apply reconstruct k m E R x hk hx tx g tw (hdg 0 7)
  intro i t
  apply sub_eq_zero.mp
  let G : C((Fin 8 → ℝ), ℝ) := ⟨fun z => z (index i) - x (index i),by fun_prop⟩
  apply hzero G t₀ ((x (index i) * C) ^ 2) htime _ t
  intro b hb'
  have hle := H γ t₀ b hb' (hd' b) i
  unfold energy at hle
  refine le_trans ?_ ((Real.sqrt_le_iff.mp hle).2)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le hb'] at hs'
  exact congrArg (fun z => G z ^ 2) (eq s hs'.1).symm

theorem gain_convergence (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (B : ℝ) (hB : (1 + l.a + l.extra) * E ≤ B)
    (hs : 1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1)
    (y : ℝ → Fin 8 → ℝ) (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hnn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hdy : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t)
    (hstart : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    Tendsto y atTop (𝓝 x) := by
  apply gain_tail k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ a b N ha hb hn hN
    B (.inl hB) hs y hy hnn hdy
  · have he : 0 ≤ l.extra := le_max_left _ _
    have ha₀ := (l.bounds (hk 10).le).1
    exact (mul_nonneg (add_nonneg (add_nonneg zero_le_one ha₀) he) hE.le).trans hB
  intro z hcl
  have hh := pool_cluster k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁.le y hy hnn hdy hstart z hcl
  exact ⟨hh.1.trans (add_le_add hB le_rfl),hh.2.trans (add_le_add hB le_rfl)⟩

end LeanTheory.CRN.Design.Sensor
