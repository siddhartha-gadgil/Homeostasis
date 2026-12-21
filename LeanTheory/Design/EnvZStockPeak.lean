/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCycleGlobal

/-! # Controlling ADP occupancy by the equilibrium substrate concentration -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters Set

/-- Linear growth in the available substrate is an upper estimate for stock growth. -/
theorem sublinear (k : Fin 11 → ℝ) (m Y M : ℝ) (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hy : 0 < Y) (h : Y ≤ M) :
    adpFraction k m M ≤ M / Y * adpFraction k m Y := by
  let Q := k 9 + k 10 + m
  let W (y : ℝ) := Q + k 8 * y
  let D (y : ℝ) := (k 1 + m) * W y + k 0 * Q
  have hQ := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  have hp (y : ℝ) (h : 0 < y) : 0 < W y := add_pos hQ (mul_pos (hk 8) h)
  have hd (y : ℝ) (h : 0 < y) : 0 < D y :=
    add_pos (mul_pos (add_pos_of_pos_of_nonneg (hk 1) hm) (hp _ h)) (mul_pos (hk 0) hQ)
  have he : W M ≤ M/Y * W Y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hy]
    unfold W Q
    linarith only [mul_le_mul_of_nonneg_right h hQ.le]
  have hm' := hy.trans_le h
  have hl : D Y ≤ D M := add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (hk 8).le))
    (add_nonneg (hk 1).le hm)) le_rfl
  change k 1 * W M / D M ≤ M/Y * (k 1 * W Y / D Y)
  rw [← mul_div_assoc, mul_left_comm (M/Y)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (hk 1).le)
    (hd _ hm').le)
  exact div_le_div_of_nonneg_left
    (mul_nonneg (hk 1).le (mul_nonneg (div_nonneg hm'.le hy.le) (hp _ hy).le)) (hd _ hy) hl

/-- The maximum of free OmpR-P and the maximum ADP stock bound one another.
Only the reference substrate enters the assumption. -/
theorem stock_peak (k : Fin 11 → ℝ) (m E R Y σ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hy : x 6 ≤ Y) (hy' : 6 * E ≤ Y) (hr : x 6 + E ≤ R)
    (hσ : adpFraction k m Y ≤ σ) (hz : σ * (l.a + l.extra) ≤ 1)
    (S : Set State) (hS : Core k m E R S)
    (hb : m = 0 → ∀ u ∈ S, l.W u < R + E) (z : State) (hz' : z ∈ S) :
    z 6 ≤ 8 / 5 * Y ∧ l.L z ≤ 2 * σ * (l.a + l.extra) * E := by
  obtain ⟨u,hu,hmax⟩ := hS.compact.exists_isMaxOn ⟨z,hz'⟩
    (show Continuous (fun v : State => v 6) by fun_prop).continuousOn
  let M := max Y (u 6)
  have hy₀ := (hx.1 6).trans_le hy
  have hM : Y ≤ M := le_max_left _ _
  have hM' := hy₀.trans_le hM
  have bound (y : State) (h : y ∈ S) : y 6 ≤ M := (hmax h).trans (le_max_right _ _)
  have hn := add_nonneg (l.bounds (hk 10).le).1 (show 0 ≤ l.extra from le_max_left _ _)
  have hs : 0 ≤ σ := by
    apply le_trans _ hσ
    have := hk 0
    have := hk 1
    have := hk 9
    have := hk 10
    have := hk 8
    unfold adpFraction
    positivity
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have upper (y : State) (h : y ∈ S) : l.L y ≤ M/Y * (σ*(l.a+l.extra)*E) := by
    apply (stock_range_at l (hk 10).le hk hm hM' bound hS h).trans
    have h₁ := (sublinear k m Y M hk hm hy₀ hM).trans
      (mul_le_mul_of_nonneg_left hσ (div_nonneg hM'.le hy₀.le))
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hn hE.le)]
  have hmY : 1 ≤ M/Y := (one_le_div hy₀).mpr hM
  have hw : E ≤ M/Y * E := le_mul_of_one_le_left hE.le hmY
  have hX : -E ≤ l.L x ∧ l.L x ≤ -E + (E + M/Y*E) := by
    refine ⟨(l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx).1,?_⟩
    have h₁ := stock_range_at l (hk 10).le hk hm hy₀
      (fun v (hv : v ∈ ({x} : Set State)) => by rw [show v = x from hv]; exact hy)
      (stationary_core hx tx) (show x ∈ ({x} : Set State) from rfl)
    linarith only [h₁,hw,mul_le_mul_of_nonneg_right hσ (mul_nonneg hn hE.le),
      mul_le_mul_of_nonneg_right hz hE.le]
  have hU (y : State) (h : y ∈ S) : -E ≤ l.L y ∧ l.L y ≤ -E + (E + M/Y*E) := by
    refine ⟨(l.range (hk 10).le hK y (hS.nonneg _ h) (hS.totals _ h)).1,?_⟩
    linarith only [upper y h,
      mul_le_mul_of_nonneg_left hz (mul_nonneg (zero_le_one.trans hmY) hE.le)]
  have pool := pool_core_width k m E R 1 x hk hm hE hx tx l (by simpa using hr)
    zero_le_one le_rfl S hS.compact hS.totals hS.nonneg hb (by
      intro y h
      obtain ⟨g,hg,hcl,hd⟩ := hS.lift y h
      exact ⟨⟨g,continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt⟩,hg,hcl,
        fun s => hasDerivAt_pi.mp (hd s)⟩) _ _ hX hU
  have hu' : u 6 ≤ Y + 2*E + M/Y*E := by
    linarith only [(abs_le.mp (pool u hu).2.1).2,hy]
  have htop : M ≤ 8/5 * Y := by
    apply max_le (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hy' (zero_le_one.trans hmY)
    have h₂ : M/Y * Y = M := div_mul_cancel₀ _ hy₀.ne'
    have h₃ : u 6 ≤ M := le_max_right _ _
    rcases le_total (u 6) Y with h|h
    · linarith
    have h₄ : M = u 6 := max_eq_right h
    linarith only [hu',hy',h₁,h₂,h₄]
  refine ⟨(bound z hz').trans htop,?_⟩
  have h₂ : M/Y ≤ 2 := (div_le_iff₀ hy₀).mpr (by linarith)
  linarith only [upper z hz',mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hs hn) hE.le)]

end LeanTheory.CRN.Design.Critical.Damping
