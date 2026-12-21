/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenReading

/-! # Nearly complete occupancy among ADP-loaded sensors -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def loadedState (a : ℝ) : State :=
  ![a,0.5-a,0.1,0.299,25.45,0.1,9.449,0.001]

def loadedRates (a : ℝ) : Fin 11 → ℝ :=
  ![(5.999-13*a)/a,12,10.049001/(0.5-a),1,98.49001,9.650001/(0.299*25.45),
    1,94.50001,0.001002/(a*9.449),0.001,0.001]

/-- With the removal complex fixed, the free ADP pool may shrink to zero
through positive values. The earlier sparse exit inequality fails. -/
theorem loaded_free {a : ℝ} (ha : 0 < a) (hu : a ≤ 0.001) :
    let k := loadedRates a
    let x := loadedState a
    let θ := x 7 / (x 0 + x 7 + x 1)
    Growth.PositiveSteady k 1 1 35 x ∧ Global k 1 1 35 ∧
    x 6 + x 7 = 0.27 * 35 ∧ Sensor.ratio k ≤ 2 ∧
    24 * x 7 * (x 6 + x 7) ≤ x 1 ^ 2 ∧
    x 7 / (x 0 + x 7) = 0.001 / (a + 0.001) ∧
    θ * k 9 + (k 9 + k 10) / 5 < θ * (1 + x 6) := by
  intro k x θ
  have hz : 0 < 0.5 - a := by linarith
  have hb : 0 < 5.999 - 13 * a := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,loadedRates] <;> positivity
  have hx : Growth.PositiveSteady k 1 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x,loadedState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> dsimp [x,loadedState,k,loadedRates] <;> field_simp <;> ring
  have hc : Sensor.ratio k ≤ 2 := by
    dsimp [Sensor.ratio,k,loadedRates]
    field_simp
    linarith
  have hf : 24 * x 7 * (x 6 + x 7) ≤ x 1 ^ 2 := by
    dsimp [x,loadedState]
    nlinarith
  refine ⟨hx,free_reading hk zero_lt_one one_pos hx (by norm_num) (by norm_num [x,loadedState])
    (by norm_num [x,loadedState]) hf (Or.inl hc),by norm_num [x,loadedState],hc,hf,rfl,?_⟩
  have ht : θ = 1 / 501 := by
    dsimp [θ,x,loadedState]
    rw [show a + 0.001 + (0.5 - a) = 0.501 by ring]
    norm_num
  rw [ht]
  norm_num [k,x,loadedRates,loadedState]

end LeanTheory.CRN.Design.Critical.Driven
