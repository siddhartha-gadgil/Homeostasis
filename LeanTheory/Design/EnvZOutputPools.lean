/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOutputShare

/-! # A time-independent comparison with the undiluted set point -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor
variable {k : Fin 11 → ℝ} {m E R P S G L Z : ℝ} {x : State}

/-- A cap on the closed output bounds productive supply even if
the catalytic share of chemical exit is unknown. -/
theorem supply_output (hk : ∀ i, 0 < k i) :
    k 0 * Sensor.ratio k ≤ k 8 * Growth.Y k := by
  have h₁ := hk 1
  have h₃ := hk 3
  have h₄ := hk 4
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  have h₀ := hk 0
  have h₂ := hk 2
  unfold Sensor.ratio Growth.Y envzACRValue
  field_simp
  linarith

theorem output_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (he : E ≤ S) (hr : 35 * S ≤ R) (hf : x 6 + x 7 = P)
    (hlo : (Z = 2 ∧ 7 * S ≤ P) ∨ (Z = 2.4 ∧ 8.4 * S ≤ P)) (hhi : P ≤ 10.5 * S)
    {B : ℝ} (hB : 0 ≤ B) (ha : (Sensor.ratio k + B) * E ≤ Z * S)
    (hb : k 0 * Sensor.ratio k ≤ (1 + B) * (k 8 * x 6)) :
    Cut.ClassGlobal k m E R := by
  have hs := hE.trans_le he
  have hR : 0 < R := by linarith only [hs,hr]
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have hu : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hc : x 5 ≤ S := by linarith only [hu,he,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ S := by linarith only [hu,he,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hp : 35 * S ≤ x 4 + x 6 + x 7 + S := by linarith only [ht,hc,hr]
  have hZ : 2 ≤ Z := by rcases hlo with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  apply output_global k m E R S x hk hm hE hR hx tx he _ _ _ hZ hB ha hb
  · suffices hv : ∃ ρ Y a b n t, ScaledShare.Band Z S (35*S) (x 6) (x 4) (x 7) ρ Y a b n t by
      obtain ⟨ρ,Y,a,b,n,t,g⟩ := hv
      exact ⟨ρ,Y,a,b,n,t,extend_band hr g⟩
    rcases hlo with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ScaledShare.moderate S _ _ _ _ (hx.1 7).le hs le_rfl
        (by linarith only [hf,h]) (by linarith only [hf,hhi]) hp
    exact ScaledShare.sucrose S _ _ _ _ (hx.1 7).le hs le_rfl
      (by linarith only [hf,h]) (by linarith only [hf,hhi]) hp
  · rcases hlo with ⟨rfl,h⟩|⟨rfl,h⟩ <;> linarith only [hf,h,hh,hs]
  linarith only [hc,hhi,ht,hf,hs,hr]


/-- Total phosphorylated regulator is enough for the comparison even
when its division into free and bound forms is unknown. -/
theorem output_pools (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hu : P ≤ 0.30 * R)
    (hs : Growth.Y k ≤ 1.2 * P)
    (ha : (7 * E ≤ P ∧ Sensor.ratio k ≤ 1.6) ∨
      (8.4 * E ≤ P ∧ Sensor.ratio k ≤ 2)) : Cut.ClassGlobal k m E R := by
  have ht : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hh : x 7 ≤ E := by linarith only [ht,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hl : 7 * E ≤ P := by rcases ha with h|h <;> linarith only [h.1,hE]
  have hb : k 0 * Sensor.ratio k ≤ (1 + 0.4) * (k 8 * x 6) := by
    have hg : Growth.Y k ≤ 1.4 * x 6 := by linarith only [hf,hh,hl,hs]
    linarith only [supply_output hk,mul_le_mul_of_nonneg_left hg (hk 8).le]
  rcases ha with ⟨h,hc⟩|⟨h,hc⟩
  · let s := min (R / 35) (P / 7)
    have he : E ≤ s := le_min (by linarith) (by linarith)
    apply output_scale hk hm hE hx tx he _ hf (Or.inl ⟨rfl,?_⟩) _ (by norm_num) _ hb
    · linarith only [show s ≤ R/35 from min_le_left _ _]
    · linarith only [show s ≤ P/7 from min_le_right _ _]
    · unfold s
      rcases le_total (R/35) (P/7) with h'|h'
      · rw [min_eq_left h']
        linarith only [hu]
      rw [min_eq_right h']
      linarith only [h,hE]
    linarith only [he,mul_le_mul_of_nonneg_right hc hE.le]
  let s := min (R / 35) (5 * P / 42)
  have he : E ≤ s := le_min (by linarith) (by linarith)
  apply output_scale hk hm hE hx tx he _ hf (Or.inr ⟨rfl,?_⟩) _ (by norm_num) _ hb
  · linarith only [show s ≤ R/35 from min_le_left _ _]
  · linarith only [show s ≤ 5*P/42 from min_le_right _ _]
  · unfold s
    rcases le_total (R/35) (5*P/42) with h'|h'
    · rw [min_eq_left h']
      linarith only [hu]
    rw [min_eq_right h']
    linarith only [h,hE]
  linarith only [he,mul_le_mul_of_nonneg_right hc hE.le]

/-- Stability from concentration readings alone, with explicit
one-sided comparisons between the three model settings. -/
theorem concentration_readings (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hu : P ≤ 0.30 * R)
    {j l : Fin 11 → ℝ} (hj : ∀ i, 0 < j i) (hl : ∀ i, 0 < l i)
    (ha : Sensor.ratio k ≤ Sensor.ratio j) (hs : Growth.Y k ≤ Growth.Y l)
    {E₁ u : ℝ} {y : ℝ → State} {z : State}
    (hw : Assay.Window j E₁ 0 u y) (he : 0 < E₁) (h₀ : y 0 0 = 0)
    (hz : envzNet.IsPosSteadyState l z) (hp : z 6 + z 7 ≤ 1.2 * P)
    (hb : (7 * E ≤ P ∧ 5 * E₁ ≤ 13 * y u 0) ∨ (8.4 * E ≤ P ∧ E₁ ≤ 3 * y u 0)) :
    Cut.ClassGlobal k m E R := by
  have hclosed : z 6 = Growth.Y l := envz_steady_OmpRP hl hz
  apply output_pools hk hm hE hx tx hr hf hu
    (by linarith only [hs,hclosed,hp,hz.1 7])
  rcases hb with ⟨hn,hb⟩|⟨hn,hb⟩
  · refine Or.inl ⟨hn,ha.trans (Assay.capture_bound hj ?_)⟩
    exact Assay.capture_of_occupancy hw h₀ he (by norm_num) (by linarith only [hb])
  refine Or.inr ⟨hn,ha.trans (Assay.capture_bound hj ?_)⟩
  exact Assay.capture_of_occupancy hw h₀ he (by norm_num) (by linarith only [hb])

end LeanTheory.CRN.Design.Critical.Damping
