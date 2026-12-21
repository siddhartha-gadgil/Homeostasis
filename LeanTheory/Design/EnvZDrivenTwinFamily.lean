/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenTwinFloor

/-! # A pool-only test at the measured phosphorylation scale -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- In the stimulated output band, two comparisons among sensor
concentrations suffice in addition to the abundance and output ranges. -/
theorem stimulated_pools {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hr : 35 * E ≤ R)
    (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hs : 60 * (y 7 + 2 * (y 3 + y 5)) ≤ y 1 + y 2)
    (ha : 34 * (y 7 + 2 * (y 3 + y 5)) ≤ y 0) :
    Global k m E R := by
  apply pools_global hk hm hE hy hr hp hs
  have hR : 0 < R := by linarith only [hr,hE]
  linarith only [mul_le_mul_of_nonneg_left hl (hy.1 0).le,
    mul_le_mul_of_nonneg_right ha hR.le,mul_pos hR (hy.1 0)]

def twinState : State :=
  ![0.6,0.198,0.2,0.0005,25.5495,0.0005,9.449,0.001]

def twinRates (m : ℝ) : Fin 11 → ℝ :=
  ![m,1.201*m/0.198,(1.2+9.651*m)/0.198,1,(1+9.451*m)/0.2,
    (1.0005+9.4505*m)/(0.0005*25.5495),1,(1+9.45*m)/0.0005,
    (1.001+0.001*m)/(0.6*9.449),1,1000]

/-- All chemical concentrations stay fixed while nucleotide exchange
slows. Each alternative in the preceding release criterion fails. -/
theorem twin_family {m : ℝ} (hm : 0 < m) (hm' : m ≤ 0.001) :
    let k := twinRates m
    let x := twinState
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k m 1 35 x ∧ Global k m 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 1 ∧
      8 * k 0 < k 4 ∧ 350 * k 0 < k 10 ∧ k 0 * 35 < 6 * k 10 * x 7 ∧
      0.25 * m * 35 < k 10 * x 7 ∧ 0.24 * 35 < Sensor.ratio k * x 0 ∧
      0.49 < m * (Sensor.ratio k * x 0) := by
  intro k x
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,twinRates] <;> positivity
  have hx : Growth.PositiveSteady k m 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,twinState]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,twinState,k,twinRates] <;> ring
  have hg : Global k m 1 35 := by
    apply stimulated_pools hk hm zero_lt_one hx
    all_goals norm_num [x,twinState]
  have ha : 0.49 < m * (Sensor.ratio k * x 0) := by
    unfold Sensor.ratio
    rw [div_mul_eq_mul_div,← mul_div_assoc,lt_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
    dsimp [x,twinState,k,twinRates]
    norm_num
    nlinarith only [hm,sq_nonneg m,pow_pos hm 3]
  have hb : 0.24 * 35 < Sensor.ratio k * x 0 := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [ha,hm']
  refine ⟨hk,hx,hg,?_,?_,?_,?_,?_,?_,hb,ha⟩
  all_goals norm_num [x,twinState,k,twinRates]
  all_goals linarith only [hm,hm']

theorem twin_unbounded (B : ℝ) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 0.001 ∧ Growth.PositiveSteady (twinRates m) m 1 35 twinState ∧
      Global (twinRates m) m 1 35 ∧ B < Sensor.ratio (twinRates m) * twinState 0 := by
  let m := 0.001 / (1 + |B|)
  have hm : 0 < m := by unfold m; positivity
  have he : m * (1 + |B|) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hm' : m ≤ 0.001 := by linarith only [he,mul_nonneg hm.le (abs_nonneg B)]
  obtain ⟨_,hx,hg,_,_,_,_,_,_,_,ha⟩ := twin_family hm hm'
  refine ⟨m,hm,hm',hx,hg,?_⟩
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [he,hm,ha,mul_le_mul_of_nonneg_left (le_abs_self B) hm.le]

end LeanTheory.CRN.Design.Critical.Driven
