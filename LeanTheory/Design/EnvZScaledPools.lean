/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScaledBudget

/-! # Absolute phosphorylated pools with no lower fraction cutoff -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

variable {k : Fin 11 → ℝ} {m E R P S G L Z : ℝ} {x : State}

/-- A smaller regulator total can be used to obtain a numerical
certificate. The true regulator total only improves the pool bound. -/
theorem extend_band {y r h R₀ ρ Y a b n t : ℝ} (hr : R₀ ≤ R)
    (g : ScaledShare.Band Z S R₀ y r h ρ Y a b n t) :
    ScaledShare.Band Z S R y r h ρ Y a b n t :=
  { g with pool := g.pool.trans (mul_le_mul_of_nonneg_left hr g.low) }

/-- S need only dominate the actual sensor total. The lower bound on
phosphorylation is in units of S, without a lower fraction of R. -/
theorem pool_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (he : E ≤ S) (hr : 35 * S ≤ R) (hf : x 6 + x 7 = P)
    (hlo : (Z = 2 ∧ 7 * S ≤ P) ∨ (Z = 2.4 ∧ 8.4 * S ≤ P)) (hhi : P ≤ 10.5 * S)
    (ha : Sensor.ratio k * E ≤ G * S)
    (hb : m * (x 6 + E) ≤ k 9 * E + L * S * (k 9 + k 10))
    (hd : Allowance Z G L) : Cut.ClassGlobal k m E R := by
  have hs := hE.trans_le he
  have hR : 0 < R := by linarith only [hs,hr]
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have hu : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hc : x 5 ≤ S := by linarith only [hu,he,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ S := by linarith only [hu,he,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hp : 35 * S ≤ x 4 + x 6 + x 7 + S := by linarith only [ht,hc,hr]
  apply scaled_global k m E R S x hk hm hE hR hx tx he _ _ _ ha hb hd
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

/-- Use the larger budget for the high phosphorylated pool. -/
theorem high_pool (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hl : 8.4 * E ≤ P) (hu : P ≤ 0.30 * R)
    (ha : Sensor.ratio k * E ≤ G * min (R / 35) (5 * P / 42))
    (hb : m * (x 6 + E) ≤ k 9 * E + L * min (R / 35) (5 * P / 42) * (k 9 + k 10))
    (hd : Allowance 2.4 G L) : Cut.ClassGlobal k m E R := by
  apply pool_scale hk hm hE hx tx _ _ hf (Or.inr ⟨rfl,?_⟩) _ ha hb hd
  all_goals rcases le_total (R/35) (5*P/42) with h|h
  all_goals first | rw [min_eq_left h] | rw [min_eq_right h]
  all_goals linarith only [hr,hl,hu,hE,h]

/-- A sufficient condition using only the two protein totals,
the phosphorylated pool and two kinetic comparisons. -/
theorem abundant_regulator (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hl : 8.4 * E ≤ P) (hu : P ≤ 0.30 * R)
    (ha : Sensor.ratio k * E ≤ 2 * min (R / 35) (5 * P / 42))
    (ho : 29 * m ≤ k 9 + k 10) : Cut.ClassGlobal k m E R := by
  apply high_pool hk hm hE hx tx hr hf hl hu ha (L := 0.4) _ (by
    exact ⟨by norm_num,by norm_num,Or.inl le_rfl⟩)
  let S := min (R / 35) (5 * P / 42)
  have he : E ≤ S := le_min (by linarith) (by linarith)
  have hh : x 6 ≤ 10.5 * S := by
    unfold S
    rcases le_total (R/35) (5*P/42) with h|h
    · rw [min_eq_left h]
      linarith only [hf,hu,hx.1 7]
    rw [min_eq_right h]
    linarith only [hf,hx.1 7,hx.1 6]
  change m * (x 6 + E) ≤ k 9 * E + 0.4 * S * (k 9 + k 10)
  have hp := (hE.trans_le he).le
  linarith only [mul_le_mul_of_nonneg_left hh hm,mul_le_mul_of_nonneg_left he hm,
    mul_le_mul_of_nonneg_right ho hp,mul_pos (hk 9) hE,mul_nonneg hm hp]


theorem moderate_regulator (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hl : 7 * E ≤ P) (hu : P ≤ 0.30 * R)
    (ha : Sensor.ratio k * E ≤ 8 / 5 * min (R / 35) (P / 7))
    (ho : 35 * m ≤ k 9 + k 10) : Cut.ClassGlobal k m E R := by
  let S := min (R / 35) (P / 7)
  have he : E ≤ S := le_min (by linarith) (by linarith)
  have hp := (hE.trans_le he).le
  have hh : P ≤ 10.5 * S := by
    unfold S
    rcases le_total (R/35) (P/7) with h|h
    · rw [min_eq_left h]
      linarith only [hu]
    rw [min_eq_right h]
    linarith only [hl,hE]
  apply pool_scale hk hm hE hx tx he _ hf (Or.inl ⟨rfl,?_⟩) hh ha (L := 1/3) _
    ⟨by norm_num,by norm_num,Or.inr (by norm_num)⟩
  · linarith only [show S ≤ R/35 from min_le_left _ _]
  · linarith only [show S ≤ P/7 from min_le_right _ _]
  linarith only [mul_le_mul_of_nonneg_left
    (show x 6 + E ≤ 11.5 * S by linarith only [hh,he,hf,hx.1 7]) hm,
    mul_le_mul_of_nonneg_right ho hp,mul_pos (hk 9) hE,mul_nonneg hm hp]

/-- A growth test with no upper bound on abundance and no lower bound
on the phosphorylated fraction apart from the absolute pool. -/
theorem pool_readings (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hr : 35 * E ≤ R) (hf : x 6 + x 7 = P) (hl : 8.4 * E ≤ P) (hu : P ≤ 0.30 * R)
    {j l : Fin 11 → ℝ} (hj : ∀ i, 0 < j i) (hj' : 0 ≤ l 7) (hl' : 0 ≤ l 10)
    (ha : Sensor.ratio k ≤ Sensor.ratio j) (hc : l 10 ≤ k 10)
    {E₁ E₂ R₂ u s T : ℝ} {y z : ℝ → State}
    (hw : Assay.Window j E₁ 0 u y) (he : 0 < E₁) (h₀ : y 0 0 = 0)
    (hb : E₁ ≤ 3 * y u 0)
    (hv : Assay.Window l E₂ R₂ s z) (hz : 0 < z 0 6 + z 0 7)
    (hh : 2 * (z s 6 + z s 7) ≤ z 0 6 + z 0 7)
    (hd : m * T = Real.log 2) (ht : 29 * s ≤ T) : Cut.ClassGlobal k m E R := by
  have hcap : Assay.Capture j 2 :=
    Assay.capture_of_occupancy hw h₀ he (by norm_num) (by linarith only [hb])
  have hrem : Assay.Removal l (29 * m) :=
    ⟨E₂,R₂,s,z,hv,Or.inl ⟨hz,hh,by linarith only [hd,mul_le_mul_of_nonneg_left ht hm.le]⟩⟩
  exact abundant_regulator hk hm.le hE hx tx hr hf hl hu
    (mul_le_mul (ha.trans (Assay.capture_bound hj hcap))
      (le_min (by linarith) (by linarith)) hE.le (by norm_num))
    (((Assay.removal_bound hj' hl' hrem).trans hc).trans (le_add_of_nonneg_left (hk 9).le))

end LeanTheory.CRN.Design.Critical.Damping
