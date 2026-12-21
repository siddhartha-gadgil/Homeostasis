/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZRelaxation

/-! # Exclusion of excursions on the limit set -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter Phase
open scoped Topology


/-- A signal with a continuous endpoint energy bound vanishing at a
common past and future accumulation point is identically zero. -/
theorem no_excursion {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (γ : ℝ → Y) (z : Y) (hp : MapClusterPt z atBot γ) (hf : MapClusterPt z atTop γ)
    (Q : C(Y × Y, ℝ)) (hq : Q (z, z) = 0) (f : ℝ → ℝ) (hc : Continuous f)
    (he : ∀ s t, s ≤ t → energy s t f ≤ Q (γ s, γ t)) (r : ℝ) : f r = 0 := by
  obtain ⟨s,hs,hs'⟩ := hp.exists_seq_tendsto
  obtain ⟨t,ht,ht'⟩ := hf.exists_seq_tendsto
  have hl := Q.continuous.continuousAt.tendsto.comp (hs.prodMk_nhds ht)
  rw [hq] at hl
  have hab : r < r + 1 := by linarith
  have hb : energy r (r + 1) f ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [hs'.eventually (eventually_le_atBot r),
      ht'.eventually (eventually_ge_atTop (r + 1))] with n hn hn'
    apply le_trans _ (he (s n) (t n) (hn.trans (hab.le.trans hn')))
    exact Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval hn hab.le hn'
      (Eventually.of_forall fun u => sq_nonneg (f u)) ((hc.pow 2).intervalIntegrable _ _))
  by_contra h
  have hpos : 0 < energy r (r + 1) f := Real.sqrt_pos.mpr
    (intervalIntegral.integral_pos hab (hc.pow 2).continuousOn (fun u _ => sq_nonneg _)
      ⟨r,⟨le_rfl,hab.le⟩,sq_pos_of_ne_zero h⟩)
  exact hpos.not_ge hb

/-- Under the gain condition a compact invariant set on the specified
totals avoiding the closed boundary consists only of the equilibrium. -/
theorem gain_core_width (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (B : ℝ) (hB : Width l x E B)
    (hs : 1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1)
    (S : Set (Fin 8 → ℝ)) (hS : IsCompact S)
    (ht : ∀ u ∈ S, envzCons u = ![E, R] ∧ ∀ i, 0 ≤ u i)
    (hbar : m = 0 → ∀ u ∈ S, l.W u < R + E)
    (lift : ∀ u ∈ S, ∃ g : C(ℝ, Fin 8 → ℝ), g 0 = u ∧ (∀ t, g t ∈ S) ∧
      ∀ t i, HasDerivAt (fun s => g s i) (Phase.velocity k m E R (g t) i) t)
    (hB₀ : 0 ≤ B) (s : ℝ) (ux : s ≤ l.L x ∧ l.L x ≤ s + B)
    (us : ∀ u ∈ S, s ≤ l.L u ∧ l.L u ≤ s + B) :
    ∀ w ∈ S, w = x := by
  intro w hw
  have pool := pool_core_width k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁.le S hS
    (fun u hu => (ht u hu).1) (fun u hu => (ht u hu).2) hbar lift B s ux us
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
  have ha' (g : ℝ → Fin 8 → ℝ) (hg : ∀ t, g t ∈ S)
      (hg' : ∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t) :
      Tendsto g atTop (𝓝 x) :=
    gain_tail k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ a b N ha hb hn hN
      B hB hs g (fun t _ => (ht _ (hg t)).1) (fun t _ => (ht _ (hg t)).2)
      (fun t _ => hg' t) hB₀ (fun z hz =>
        (pool z (hS.isClosed.mem_of_mapClusterPt hz (Eventually.of_forall hg))).2)
  have hbnd (z) (hz : z ∈ S) :
      |z 6 - x 6| ≤ B + ρ * E + r ∧ |z 4 - x 4| ≤ B + E + r := by
    have he := (pool z hz).2
    constructor <;> linarith only [he.1,he.2,hr']
  obtain ⟨g,hg,hcl,hdg⟩ := lift w hw
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  have hf := ha' g hcl hdg
  have hp := past_return _ cv S hS x ha' g hcl hdg
  have hxS : x ∈ S := hS.isClosed.mem_of_tendsto hf (Eventually.of_forall hcl)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let u : C(S, Fin 8 → ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  let γ : C(ℝ, S) := ⟨fun t => ⟨g t,hcl t⟩,g.continuous.subtype_mk _⟩
  let z : S := ⟨x,hxS⟩
  have hf' : Tendsto γ atTop (𝓝 z) := tendsto_subtype_rng.mpr hf
  have hp' : MapClusterPt z atBot γ := by
    obtain ⟨ψ,hψ,hψ'⟩ := hp.exists_seq_tendsto
    exact MapClusterPt.of_comp hψ' (show Tendsto (γ ∘ ψ) atTop (𝓝 z) from
      tendsto_subtype_rng.mpr hψ).mapClusterPt
  obtain ⟨Q,hQ,H⟩ := endpoint_gain k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ u
    (fun v => (ht _ v.property).1) a b N ha hb hn hN (1.011+r) B (B + ρ * E + r)
    (B + E + r) (by linarith) (by positivity) (by positivity) hB
    (fun v => hbnd _ v.property) hgain
  rw [← hg]
  apply reconstruct k m E R x hk hx tx g (ht _ (hcl 0)).1 (hdg 0 7)
  intro i t
  apply sub_eq_zero.mp
  apply no_excursion γ z hp' hf'.mapClusterPt
    ⟨fun v => x (index i) * Q v,by fun_prop⟩ (by simp [hQ z rfl])
    (fun s => g s (index i) - x (index i)) (by fun_prop) _ t
  exact fun a b hab => H γ a b hab (fun s _ => hdg s) i

theorem gain_core (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (B : ℝ) (hB : (1 + l.a + l.extra) * E ≤ B)
    (hs : 1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1)
    (S : Set (Fin 8 → ℝ)) (hS : IsCompact S)
    (ht : ∀ u ∈ S, envzCons u = ![E, R] ∧ ∀ i, 0 ≤ u i)
    (hbar : m = 0 → ∀ u ∈ S, l.W u < R + E)
    (lift : ∀ u ∈ S, ∃ g : C(ℝ, Fin 8 → ℝ), g 0 = u ∧ (∀ t, g t ∈ S) ∧
      ∀ t i, HasDerivAt (fun s => g s i) (Phase.velocity k m E R (g t) i) t) :
    ∀ w ∈ S, w = x := by
  refine gain_core_width k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ a b N ha hb hn hN
    B (.inl hB) hs S hS ht hbar lift ?_ (-E) ?_ ?_
  · have he : 0 ≤ l.extra := le_max_left _ _
    have ha₀ := (l.bounds (hk 10).le).1
    exact (mul_nonneg (add_nonneg (add_nonneg zero_le_one ha₀) he) hE.le).trans hB
  · refine ⟨(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
      (fun i => (hx.1 i).le) tx).1,?_⟩
    linarith only [hB,(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
      (fun i => (hx.1 i).le) tx).2.1]
  intro u hu
  refine ⟨(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) u
    (ht u hu).2 (ht u hu).1).1,?_⟩
  linarith only [hB,(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) u
    (ht u hu).2 (ht u hu).1).2.1]

/-- The scalar gain test allows arbitrary starting totals for positive
dilution. The closed system still requires the specified totals. -/
theorem gain_relaxed (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (B : ℝ) (hB : (1 + l.a + l.extra) * E ≤ B)
    (hs : 1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1)
    (y : ℝ → Fin 8 → ℝ) (hy : m = 0 → ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hnn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hdy : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (velocity k m E R (y t) i) t)
    (hstart : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    Tendsto y atTop (𝓝 x) := by
  rcases hm.eq_or_lt with hz | hm'
  · exact gain_convergence k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ a b N ha hb hn hN
      B hB hs y (hy hz.symm) hnn hdy hstart
  obtain ⟨⟨M,hM⟩,ht⟩ := relaxed_box k m E R hm' y hnn hdy
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => M)
  let S := {z | MapClusterPt z atTop y}
  have hK : IsCompact K := isCompact_Icc
  have hmem : ∀ᶠ t in atTop, y t ∈ K := (eventually_gt_atTop 0).mono hM
  have hS : IsCompact S := hK.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hz => hK.isClosed.mem_of_mapClusterPt hz hmem)
  apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
  intro w _ hw
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  refine gain_core k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ a b N ha hb hn hN
    B hB hs S hS ht (fun e => (hm'.ne' e).elim) ?_ w hw
  intro v hv
  obtain ⟨g,hg,hcl,hdg,_⟩ := LimitPaths.through_cluster _ cv y K hK hM hdy v hv
  exact ⟨g,hg,hcl,hdg⟩

end LeanTheory.CRN.Design.Sensor
