/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZResidence
public import LeanTheory.Design.EnvZStockGlobal

/-! # Stability from rapid return to the ADP branch -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Set

variable {k : Fin 11 → ℝ} {m E R r f v t p c : ℝ} {x : State}

/-- Measured-pool stability for rapid ADP return. The binding rate of
phosphorylated regulator is unrestricted. -/
theorem return_attractor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k * E ≤ x 6) (hd : loadRate m E R f ≤ k 9)
    (hr : (0 < m ∧ Sensor.ratio k * (k 0 + m) * E ≤ m * (R - r)) ∨
      r + (2 + Sensor.ratio k) * E ≤ x 4)
    (hv : 0 < v) (h : ReturnBound k r v t p c)
    (hw : 2 * Sensor.ratio k * (k 0 + m) * E ≤ (11 * R / 150 - E) * (m + v)) :
    Attractor k m E R x := by
  have hpos : 0 < R := by linarith
  have hX := stationary_core hx tx
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx ha
  obtain ⟨ρ,a,b,N,B,hρ,h₀,h₁,ha',hb,hn,hN,hB,hs⟩ :=
    measured_numbers k m E R f x hE hx tx hR hf hf₀ hf₁ 0 le_rfl (by norm_num)
  have hbound : 11 * R / 150 ≤ B := by unfold poolWidth at hB; linarith
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have hRate : l.rate ≤ k 9 := by
    apply le_trans _ hd
    apply (le_div_iff₀ hE).mpr
    rw [potential_rate k m E R x hk hx l tx]
    apply mul_le_mul_of_nonneg_left _ hm
    have hl := (l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx).1
    unfold Potential.W
    linarith [hx.1 7]
  have hO : (k 10 + l.rate) / (freeze k x hk hx.1).K ≤ 1 := by
    apply (div_le_one (add_pos (hk 9) (hk 10))).mpr
    linarith
  obtain ⟨hl,hα,hc,hcp,hp,ht,_⟩ := l.bounds (hk 10).le
  change l.a ≤ Sensor.ratio k at hα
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
  have hXb : m = 0 → ∀ z ∈ ({x} : Set State), 0 < W k z := by
    intro _ z hz
    rw [show z = x from hz]
    obtain ⟨ha₀,ht₀,hβ,_⟩ := coeff hk
    unfold W
    have hn := hx.1
    exact add_pos_of_nonneg_of_pos (by
      have h0 := hn 0
      have h1 := hn 1
      have h2 := hn 2
      have h5 := hn 5
      have h7 := hn 7
      positivity) (hn 4)
  have small {S : Set State} (hS : Core k m E R S)
      (hbar : m = 0 → ∀ z ∈ S, 0 < W k z) (u : State) (hu : u ∈ S) :
      E + 2 * l.a * (E - (u 0 + u 7)) ≤ B := by
    have hm' := add_pos_of_nonneg_of_pos hm hv
    have floor : ∀ z ∈ S, r ≤ z 4 := by
      intro z hz
      rcases hr with ⟨hp,hr⟩|hr
      · exact free_floor hk hp hS hz hr
      have hbnd := (pool_core k m E R ρ x hk hm hE hx tx l hρ h₀ h₁.le S hS.compact
        hS.totals hS.nonneg (barrier hS hbar) (lift hS) z hz).2.2
      rw [show l.extra = 0 from max_eq_left (sub_nonpos.mpr hO)] at hbnd
      linarith only [hr,(abs_le.mp hbnd).1,mul_le_mul_of_nonneg_right hα hE.le]
    have he := mul_le_mul_of_nonneg_left (outside_of_floor hk hm hS hu floor hv h) hl
    apply le_of_mul_le_mul_right _ hm'
    linarith only [he,hw,
      mul_le_mul_of_nonneg_right hα (mul_pos (add_pos_of_pos_of_nonneg (hk 0) hm) hE).le,
      mul_le_mul_of_nonneg_right hbound hm'.le]
  have width : Width l x E B := by
    have hex : l.extra = 0 := max_eq_left (sub_nonpos.mpr hO)
    right; right
    simpa [hex] using small hX hXb x rfl
  have band {S : Set State} (hS : Core k m E R S)
      (hbar : m = 0 → ∀ z ∈ S, 0 < W k z) (u : State) (hu : u ∈ S) :
      l.a * E - B ≤ l.L u ∧ l.L u ≤ l.a * E - B + B := by
    have hnn := hS.nonneg u hu
    have he : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals _ hu) 0
    have he' : l.extra = 0 := max_eq_left (sub_nonpos.mpr hO)
    have hub := (l.range (hk 10).le hK u hnn (hS.totals _ hu)).2.1
    rw [he'] at hub
    refine ⟨?_,by linarith only [hub]⟩
    have hh := div_nonneg (add_nonneg (hk 10).le l.nonneg) (freeze k x hk hx.1).hK.le
    unfold Potential.L
    linarith only [small hS hbar u hu,hbound,hR,hE,he,hnn 0,hnn 1,
      mul_nonneg hh (hnn 7),mul_le_mul_of_nonneg_right ht (hnn 2),
      mul_le_mul_of_nonneg_right (hc.trans hcp) (hnn 3),mul_le_mul_of_nonneg_right hc (hnn 5)]
  intro S hS hbar
  exact gain_core_width k m E R ρ x hk hm hE hpos hx tx l hρ h₀ h₁ a b N ha' hb hn hN
    B width hs S hS.compact (fun u h => ⟨hS.totals u h,hS.nonneg u h⟩)
    (barrier hS hbar) (lift hS) (by linarith) (l.a * E - B) (band hX hXb x rfl) (band hS hbar)

theorem return_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k * E ≤ x 6) (hd : loadRate m E R f ≤ k 9)
    (hr : Sensor.ratio k * (k 0 + m) * E ≤ m * (R - r))
    (hv : 0 < v) (h : ReturnBound k r v t p c)
    (hw : 2 * Sensor.ratio k * (k 0 + m) * E ≤ (11 * R / 150 - E) * (m + v)) :
    Global k m E R := by
  exact global_of_attractor hk hm hE (by linarith) x hx
    (return_attractor hk hm.le hE hx (equilibrium_totals hm x hx.2) hR hf hf₀ hf₁
      ha hd (.inl ⟨hm,hr⟩) hv h hw)

end LeanTheory.CRN.Design.Critical.Filters
