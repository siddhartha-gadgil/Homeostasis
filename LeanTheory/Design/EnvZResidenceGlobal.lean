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
theorem return_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x)
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k * E ≤ x 6) (hd : loadRate m E R f ≤ k 9)
    (hr : Sensor.ratio k * (k 0 + m) * E ≤ m * (R - r))
    (hv : 0 < v) (h : ReturnBound k r v t p c)
    (hw : 2 * Sensor.ratio k * (k 0 + m) * E ≤ (11 * R / 150 - E) * (m + v)) :
    Global k m E R := by
  have hpos : 0 < R := by linarith
  have tx := equilibrium_totals hm x hx.2
  have hX := stationary_core hx tx
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm.le hx tx ha
  obtain ⟨ρ,a,b,N,B,hρ,h₀,h₁,ha',hb,hn,hN,hB,hs⟩ :=
    measured_numbers k m E R f x hE hx tx hR hf hf₀ hf₁ 0 le_rfl (by norm_num)
  have hbound : 11 * R / 150 ≤ B := by unfold poolWidth at hB; linarith
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have hRate : l.rate ≤ k 9 := by
    apply le_trans _ hd
    apply (le_div_iff₀ hE).mpr
    rw [potential_rate k m E R x hk hx l tx]
    apply mul_le_mul_of_nonneg_left _ hm.le
    have hl := (l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx).1
    unfold Potential.W
    linarith [hx.1 7]
  have hO : (k 10 + l.rate) / (freeze k x hk hx.1).K ≤ 1 := by
    apply (div_le_one (add_pos (hk 9) (hk 10))).mpr
    linarith
  obtain ⟨hl,hα,hc,hcp,hp,ht,_⟩ := l.bounds (hk 10).le
  change l.a ≤ Sensor.ratio k at hα
  have small {S : Set State} (hS : Core k m E R S) (u : State) (hu : u ∈ S) :
      E + 2 * l.a * (E - (u 0 + u 7)) ≤ B := by
    have hm' := add_pos hm hv
    have he := mul_le_mul_of_nonneg_left (outside hk hm hS hu hr hv h) hl
    apply le_of_mul_le_mul_right _ hm'
    linarith only [he,hw,mul_le_mul_of_nonneg_right hα (mul_pos (add_pos (hk 0) hm) hE).le,
      mul_le_mul_of_nonneg_right hbound hm'.le]
  have width : Width l x E B := .inr (.inr ⟨hO,small hX x rfl⟩)
  have band {S : Set State} (hS : Core k m E R S) (u : State) (hu : u ∈ S) :
      l.a * E - B ≤ l.L u ∧ l.L u ≤ l.a * E - B + B := by
    have hnn := hS.nonneg u hu
    have he : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals _ hu) 0
    have he' : l.extra = 0 := max_eq_left (sub_nonpos.mpr hO)
    have hub := (l.range (hk 10).le hK u hnn (hS.totals _ hu)).2.1
    rw [he'] at hub
    refine ⟨?_,by linarith only [hub]⟩
    have hh := div_nonneg (add_nonneg (hk 10).le l.nonneg) (freeze k x hk hx.1).hK.le
    unfold Potential.L
    linarith only [small hS u hu,hbound,hR,hE,he,hnn 0,hnn 1,
      mul_nonneg hh (hnn 7),mul_le_mul_of_nonneg_right ht (hnn 2),
      mul_le_mul_of_nonneg_right (hc.trans hcp) (hnn 3),mul_le_mul_of_nonneg_right hc (hnn 5)]
  apply global_of_attractor hk hm hE hpos x hx
  intro S hS _
  apply gain_core_width k m E R ρ x hk hm.le hE hpos hx tx l hρ h₀ h₁ a b N ha' hb hn hN
    B width hs S hS.compact (fun u h => ⟨hS.totals u h,hS.nonneg u h⟩)
    (fun he => (hm.ne' he).elim) _ (by linarith) (l.a * E - B) (band hX x rfl) (band hS)
  intro u hu
  obtain ⟨g,hg,hcl,hd'⟩ := hS.lift u hu
  exact ⟨⟨g,continuous_iff_continuousAt.mpr fun s => (hd' s).continuousAt⟩,hg,hcl,
    fun s => hasDerivAt_pi.mp (hd' s)⟩

end LeanTheory.CRN.Design.Critical.Filters
