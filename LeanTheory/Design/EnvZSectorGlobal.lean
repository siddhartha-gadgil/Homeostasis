/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSectorLoop
public import LeanTheory.Design.EnvZResidenceClass

/-! # Global convergence from dissipation on the removal edge -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Sensor.SectorEnergy Set Filter
open scoped Topology

/-- A continuous endpoint estimate on compact cores implies global stability. -/
theorem from_endpoints (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (B : ℝ) (hB : ∀ S, Core k m E R S →
      (m = 0 → ∀ u ∈ S, l.W u < R + E) → ∀ z ∈ S, l.L z ≤ -E + B)
    (Hend : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (y : C(Y, State)), (∀ z, envzCons (y z) = ![E, R]) → (∀ z i, 0 ≤ y z i) →
      (∀ z, |y z 6 - x 6| ≤ B + ρ * E ∧ |y z 4 - x 4| ≤ B + E) →
      ∃ Q : C(Y × Y, ℝ), (∀ z, y z = x → Q (z, z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
        (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun a => y (γ a) i)
          (velocity k m E R (y (γ r)) i) r) →
        ∀ i : Fin 6, energy s t (fun a => y (γ a) (index i) - x (index i)) ≤
          x (index i) * Q (γ s, γ t)) : Cut.ClassGlobal k m E R := by
  suffices hat : Attractor k m E R x by
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    apply Cut.class_global hk hE hr hm
    · intro hm'
      have h₀ := drift (m := m) (E := E) (R := R) hk x
      rw [show velocity k m E R x = 0 from funext hx.2,hm',zero_mul,add_zero,
        show W k 0 = 0 by simp [W]] at h₀
      have heq := (mul_eq_zero.mp h₀.symm).resolve_left (mul_pos (coeff hk).2.2.2 (hx.1 0)).ne'
      linarith [hx.1 4,hx.1 5,hx.1 7]
    intro S hS hb a ha b hb'
    exact (hat S hS hb a ha).trans (hat S hS hb b hb').symm
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have barrier {S : Set State} (hS : Core k m E R S)
      (hu : m = 0 → ∀ z ∈ S, 0 < W k z) : m = 0 → ∀ z ∈ S, l.W z < R + E := by
    intro e z hz
    have hp : 0 < z 0 := by
      subst m
      exact Core.adp hk hE hS z hz (hu rfl z hz)
    have hn := hS.nonneg z hz
    have he : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals _ hz) 0
    exact l.start (hk 10).le hK z hn (hS.totals _ hz)
      (.inr (by linarith [hn 1,hn 2,hn 5,hn 7]))
  have lift {S : Set State} (hS : Core k m E R S) (u : State) (hu : u ∈ S) :
      ∃ g : C(ℝ, State), g 0 = u ∧ (∀ t, g t ∈ S) ∧
        ∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t := by
    obtain ⟨g,hg,hcl,hd'⟩ := hS.lift u hu
    exact ⟨⟨g,continuous_iff_continuousAt.mpr fun s => (hd' s).continuousAt⟩,hg,hcl,
      fun s => hasDerivAt_pi.mp (hd' s)⟩
  intro S hS hbar w hw
  have range (S) (h : Core k m E R S) (hb : m = 0 → ∀ u ∈ S, l.W u < R + E)
      (z) (hz : z ∈ S) : -E ≤ l.L z ∧ l.L z ≤ -E+B :=
    ⟨(l.range (hk 10).le hK z (h.nonneg _ hz) (h.totals _ hz)).1,hB S h hb z hz⟩
  have bx : m = 0 → ∀ u ∈ ({x} : Set State), l.W u < R + E := by
    intro _ u hu
    rw [show u = x from hu]
    have h₀ := (l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx).1
    have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    unfold Potential.W
    linarith only [h₀,ht,hx.1 4,hx.1 5,hx.1 7]
  have pool := pool_core_width k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁ S hS.compact
    hS.totals hS.nonneg (barrier hS hbar) (lift hS) B (-E)
    (range _ (Filters.stationary_core hx tx) bx x rfl) (range S hS (barrier hS hbar))
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.compact
  let u : C(S, State) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨Q,hQ,H⟩ := Hend u
    (fun z => hS.totals _ z.property) (fun z => hS.nonneg _ z.property)
    (fun z => (pool _ z.property).2)
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  have ha' (g : ℝ → Fin 8 → ℝ) (hg : ∀ t, g t ∈ S)
      (hg' : ∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t) :
      Tendsto g atTop (𝓝 x) := by
    let γ : C(ℝ,S) := ⟨fun t => ⟨g t,hg t⟩,(continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_pi.mpr (hg' t)).continuousAt).subtype_mk _⟩
    apply hS.compact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hg)
    intro z hz hcl
    obtain ⟨p,hp,_,hdp,hzero⟩ := LimitPaths.through_cluster _ cv g S hS.compact
      (fun t _ => hg t) (fun t _ => hg' t) z hcl
    have tz := hS.totals _ hz
    rw [← hp] at tz ⊢
    apply reconstruct k m E R x hk hx tx p tz (hdp 0 7)
    intro i t
    apply sub_eq_zero.mp
    let G : C(State,ℝ) := ⟨fun z => z (index i) - x (index i),by fun_prop⟩
    apply hzero G 1 ((x (index i) * ‖Q‖)^2) le_rfl _ t
    intro b hb'
    have hle := (H γ 1 b hb' (fun s _ => hg' s) i).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Q.norm_coe_le_norm _)) (hx.1 _).le)
    unfold energy at hle
    exact (Real.sqrt_le_iff.mp hle).2
  obtain ⟨g,hg,hcl,hdg⟩ := lift hS w hw
  have hf := ha' g hcl hdg
  have hp := past_return _ cv S hS.compact x ha' g hcl hdg
  have hxS : x ∈ S := hS.compact.isClosed.mem_of_tendsto hf (Eventually.of_forall hcl)
  let γ : C(ℝ, S) := ⟨fun t => ⟨g t,hcl t⟩,g.continuous.subtype_mk _⟩
  let z : S := ⟨x,hxS⟩
  have hf' : Tendsto γ atTop (𝓝 z) := tendsto_subtype_rng.mpr hf
  have hp' : MapClusterPt z atBot γ := by
    obtain ⟨ψ,hψ,hψ'⟩ := hp.exists_seq_tendsto
    exact MapClusterPt.of_comp hψ' (show Tendsto (γ ∘ ψ) atTop (𝓝 z) from
      tendsto_subtype_rng.mpr hψ).mapClusterPt
  rw [← hg]
  apply reconstruct k m E R x hk hx tx g (hS.totals _ (hcl 0)) (hdg 0 7)
  intro i t
  apply sub_eq_zero.mp
  apply no_excursion γ z hp' hf'.mapClusterPt
    ⟨fun v => x (index i) * Q v,by fun_prop⟩ (by simp [hQ z rfl])
    (fun s => g s (index i) - x (index i)) (by fun_prop) _ t
  exact fun a b hab => H γ a b hab (fun s _ => hdg s) i

/-- A scalar test using the equilibrium free ADP occupancy. -/
theorem certified (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (B D j q c : ℝ) (hc : 1.011 < c)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hd : E ≤ D * x 0)
    (wgt δ : ℝ) (hw' : 0 < wgt) (hδ : 0 ≤ δ)
    (hj : Certificate m (k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)
      (l.rate * x 3 / x 4) D j wgt δ)
    (hQ : (D * B / 2) ^ 2 * (1 + 4 * δ) + (j * (3 * (B + E) / 2)) ^ 2 ≤ q ^ 2)
    (hB : (1 + l.a + l.extra) * E ≤ B)
    (hs : c * SectorEnergy.gain x B E (B + ρ * E) q < 1) : Cut.ClassGlobal k m E R := by
  have hb : 0 ≤ B := le_trans (mul_nonneg (add_nonneg (add_nonneg zero_le_one
    (l.bounds (hk 10).le).1) (le_max_left _ _)) hE.le) hB
  have hupper (S) (h : Core k m E R S) (z) (hz : z ∈ S) : l.L z ≤ -E+B := by
    have h₁ := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
      z (h.nonneg _ hz) (h.totals _ hz)).2.1
    linarith only [h₁,hB]
  apply from_endpoints k m E R ρ x hk hm hE hr hx tx l hρ hρ₀ hρ₁ B
    (fun S h _ => hupper S h)
  intro Y _ _ _ _ y ty nn hy
  exact endpoint k m E R x hk hm hE hx tx l y ty nn
    B (B + ρ * E) D j q c hc (by positivity) hb hD hq hd wgt δ hw' hδ hj hQ (.inl hB) hy hs

/-- A scalar test using the equilibrium free ADP occupancy. -/
theorem sector_global (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (B D j q c : ℝ) (hc : 1.011 < c)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hd : E ≤ D * x 0)
    (hj : D * (l.rate * x 3 / x 4) ^ 2 ≤
      2 * (m + l.rate * x 3 / x 4) * (k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0) * j ^ 2)
    (hQ : (D * B / 2) ^ 2 + (j * (3 * (B + E) / 2)) ^ 2 ≤ q ^ 2)
    (hB : (1 + l.a + l.extra) * E ≤ B)
    (hs : c * SectorEnergy.gain x B E (B + ρ * E) q < 1) : Cut.ClassGlobal k m E R := by
  have hu := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  apply certified k m E R ρ x hk hm hE hr hx tx l hρ hρ₀ hρ₁ B D j q c hc hD hq hd
    _ 0 hu le_rfl _ _ hB hs
  · intro a W L Z ha ha'
    simpa using dissipate _ _ _ _ _ a W L Z hm hu hv ha ha' hj
  · simpa using hQ

end LeanTheory.CRN.Design.Critical.Damping
