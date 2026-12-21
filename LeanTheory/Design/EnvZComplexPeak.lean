/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFluxBudget

/-! # Separate control of ADP occupancy and the removal complex -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters Set

/-- The bound for the removal complex scales with its own equilibrium occupancy. -/
theorem removal_peak (k : Fin 11 → ℝ) (m E R M : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hM : x 6 ≤ M)
    {S : Set State} (hS : Core k m E R S) (hy : ∀ u ∈ S, u 6 ≤ M)
    {z : State} (hz : z ∈ S) :
    z 7 ≤ M / x 6 * (x 7 / (x 0 + x 7 + x 1)) * E := by
  obtain ⟨_,h⟩ := peaks hS ⟨z,hz⟩ 0
  obtain ⟨v,hv,hev,hsv⟩ := at_peak hS (h 6)
  have hh (u : State) (hu : u ∈ S) : |obs 0 6 u| = u 7 := by
    rw [show obs 0 6 u = u 7 by norm_num [obs,Filters.read], abs_of_nonneg (hS.nonneg u hu 7)]
  apply ((hh z hz).symm.trans_le (((h 6).bound z hz).trans_eq (hev.symm.trans (hh v hv)))).trans
  norm_num [Filters.speed,Filters.read,velocity,envz_field] at hsv
  have ha := hk 0
  have hb := hk 1
  have hn := hk 9
  have ho := hk 10
  have hk' := hk 8
  have h₆ := hx.1 6
  have hp := h₆.trans_le hM
  let Q := k 9 + k 10 + m
  let D (y : ℝ) := (k 1 + m) * (Q + k 8 * y) + k 0 * Q
  have hd (y : ℝ) (h : 0 < y) : 0 < D y := by unfold D Q; positivity
  have hw : 0 < Q + k 8 * M := by unfold Q; positivity
  have bound : v 7 ≤ k 1 * (k 8 * M) / D M * E := by
    apply le_of_mul_le_mul_left _ hw
    have h₁ : (Q + k 8 * M) * v 7 ≤ k 8 * M * (v 0 + v 7) := by
      unfold Q
      linarith only [hsv,mul_le_mul_of_nonneg_left (hy v hv)
        (mul_nonneg hk'.le (hS.nonneg v hv 0))]
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_left (adp_stock_at hk hm hp hy hS hv)
      (mul_pos hk' hp).le).trans_eq
    change k 8 * M * (k 1 * (Q + k 8 * M) / D M * E) = _
    ring
  have h₀ := hx.2 0
  have h₇ := hx.2 7
  norm_num [envz_field] at h₀ h₇
  have hX := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  have he : x 7 / (x 0 + x 7 + x 1) = k 1 * (k 8 * x 6) / D (x 6) := by
    rw [div_eq_div_iff hX.ne' (hd _ h₆).ne']
    unfold D Q
    linarith only [congrArg (fun z => k 8 * x 6 * z) h₀,
      congrArg (fun z => (k 8 * x 6 + k 0 + k 1 + m) * z) h₇]
  rw [he]
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ hE.le
  rw [← mul_div_assoc,show M / x 6 * (k 1 * (k 8 * x 6)) = k 1 * (k 8 * M) by field_simp]
  apply div_le_div_of_nonneg_left (by positivity) (hd _ h₆)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hM hk'.le)) (add_nonneg hb.le hm)) le_rfl


/-- The two contributions are weighted by different conditional fractions. -/
theorem split_upper (k : Fin 11 → ℝ) (m E R M γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hM : 2 * x 6 ≤ M)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ)
    {S : Set State} (hS : Core k m E R S) (hy : ∀ u ∈ S, u 6 ≤ M)
    {z : State} (hz : z ∈ S) :
    l.L z ≤ M / x 6 * ((γ * l.a + θ * l.extra) * E) := by
  have hy' : x 6 ≤ M := by linarith only [hM,hx.1 6]
  have hr : 0 ≤ M / x 6 := div_nonneg ((hx.1 6).trans_le hy').le (hx.1 6).le
  have hn := hS.nonneg z hz
  have hX : z 0 + z 7 ≤ M / x 6 * γ * E := by
    rcases hg with h|h
    · have he : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals _ hz) 0
      have ht : 2 ≤ M / x 6 := (le_div_iff₀ (hx.1 6)).mpr hM
      rw [h]
      linarith only [he,hn 1,hn 2,hn 3,hn 5,mul_le_mul_of_nonneg_right ht hE.le]
    apply (adp_stock_at hk hm ((hx.1 6).trans_le hy') hy hS hz).trans
    apply mul_le_mul_of_nonneg_right _ hE.le
    apply (sublinear k m (x 6) M hk hm (hx.1 6) hy').trans
    rw [stock_identity k m E R x hk hm hx]
    exact mul_le_mul_of_nonneg_left h hr
  have hh : z 7 ≤ M / x 6 * θ * E :=
    (removal_peak k m E R M x hk hm hE hx hy' hS hy hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hr) hE.le)
  obtain ⟨ha,_,_,hc,hp,_,ht⟩ := l.bounds (hk 10).le
  have hu : (k 10 + l.rate) / (freeze k x hk hx.1).K - 1 ≤ l.extra := le_max_right _ _
  unfold Potential.L
  linarith only [mul_le_mul_of_nonneg_right hu (hn 7),mul_le_mul_of_nonneg_left hX ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ l.extra from le_max_left _ _),
    mul_nonpos_of_nonpos_of_nonneg ht (hn 2),mul_nonpos_of_nonpos_of_nonneg hp (hn 3),
    mul_nonpos_of_nonpos_of_nonneg (hc.trans hp) (hn 5)]


/-- Bootstrap from an unknown output maximum, uniformly in the removal rates. -/
theorem split_peak (k : Fin 11 → ℝ) (m E R γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hy : 6 * E ≤ x 6) (hr : x 6 + E ≤ R)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ)
    (hz : γ * l.a + θ * l.extra ≤ 1)
    (S : Set State) (hS : Core k m E R S)
    (hb : m = 0 → ∀ u ∈ S, l.W u < R + E) (z : State) (hz' : z ∈ S) :
    z 6 ≤ 2 * x 6 ∧ l.L z ≤ 2 * (γ * l.a + θ * l.extra) * E := by
  obtain ⟨u,hu,hmax⟩ := hS.compact.exists_isMaxOn ⟨z,hz'⟩
    (show Continuous (fun v : State => v 6) by fun_prop).continuousOn
  let M := max (2 * x 6) (u 6)
  have hM : 2 * x 6 ≤ M := le_max_left _ _
  have hM' : x 6 ≤ M := by linarith [hx.1 6]
  have bound (y : State) (h : y ∈ S) : y 6 ≤ M := (hmax h).trans (le_max_right _ _)
  have hmY : 1 ≤ M / x 6 := (one_le_div (hx.1 6)).mpr hM'
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have range {T : Set State} (ht : Core k m E R T) (hy' : ∀ y ∈ T, y 6 ≤ M)
      (y : State) (h : y ∈ T) : -E ≤ l.L y ∧ l.L y ≤ -E + (E + M / x 6 * E) := by
    refine ⟨(l.range (hk 10).le hK y (ht.nonneg _ h) (ht.totals _ h)).1,?_⟩
    apply (split_upper k m E R M γ θ x hk hm hE hx hM l hg hd ht hy' h).trans
    linarith only [mul_le_mul_of_nonneg_left hz
      (mul_nonneg (zero_le_one.trans hmY) hE.le)]
  have hX := range (stationary_core hx tx) (fun v (hv : v ∈ ({x} : Set State)) =>
    by rw [show v = x from hv]; exact hM') x rfl
  have pool := pool_core_width k m E R 1 x hk hm hE hx tx l (by simpa using hr)
    zero_le_one le_rfl S hS.compact hS.totals hS.nonneg hb (by
      intro y h
      obtain ⟨g,hg,hcl,hd⟩ := hS.lift y h
      exact ⟨⟨g,continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt⟩,hg,hcl,
        fun s => hasDerivAt_pi.mp (hd s)⟩) _ _ hX (range hS bound)
  have htop : M = 2 * x 6 := by
    have h₁ := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hmY)
    have h₂ : M / x 6 * x 6 = M := div_mul_cancel₀ _ (hx.1 6).ne'
    rcases le_total (u 6) (2 * x 6) with h|h
    · exact max_eq_left h
    have h₄ : M = u 6 := max_eq_right h
    apply le_antisymm _ hM; linarith only [(abs_le.mp (pool u hu).2.1).2,hy,h₁,h₂,h₄,hM,hE]
  refine ⟨(bound z hz').trans_eq htop,?_⟩
  apply (split_upper k m E R M γ θ x hk hm hE hx hM l hg hd hS bound hz').trans_eq
  rw [htop,mul_div_cancel_right₀ _ (hx.1 6).ne',mul_assoc]

end LeanTheory.CRN.Design.Critical.Damping
