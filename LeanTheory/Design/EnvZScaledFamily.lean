/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZScaledPools

/-! # An exact family with constant phosphorylated pool and growing regulator total -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

namespace ScaledFamily
open Filters

def state (R : ℝ) : State :=
  ![67/100,1/100,1/100,1/10,R-9.46,1/100,925/100,1/5]

def rates (R : ℝ) : Fin 11 → ℝ :=
  ![672/67,759,1518,1,1516,150.7/(R-9.46),1,1505,2400/2479,1,28]

theorem balances {R : ℝ} (hr : 35 ≤ R) : (∀ i, 0 < rates R i) ∧
    Growth.PositiveSteady (rates R) 1 1 R (state R) ∧
    envzCons (state R) = ![1, R] ∧ state R 6 + state R 7 = 9.45 := by
  have hp : 0 < R - 9.46 := by linarith
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [rates]
    linarith
  · intro i
    fin_cases i <;> norm_num [state]
    linarith
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    have hne : R * 50 - 473 ≠ 0 := by linarith
    have hne' : R - 473 / 50 ≠ 0 := by linarith
    fin_cases i <;> norm_num [rates,state] <;> field_simp <;> ring
  · funext i
    fin_cases i <;> norm_num [envzCons,state]
    ring
  · norm_num [state]

/-- At the left endpoint even the free choice of competition and
residence bounds in the previous quadratic test cannot cover this case. -/
theorem separation :
    let k := rates 35
    let x := state 35
    Cut.ClassGlobal k 1 1 35 ∧ x 6 + x 7 = 27/100 * 35 ∧
      (¬ ∃ G L : ℝ, Sensor.ratio k ≤ G ∧
        loadRate 1 1 35 (27/100) ≤ k 9 + L * (k 9 + k 10) ∧ G + L ≤ 2) ∧
      k 9 + 2 * (k 9 + k 10) < ceiling (k 2) (k 3) (k 4) (k 7) ∧
      (let θ := min (1/2) (x 7 / (x 0 + x 7 + x 1))
       k 9 + k 10 + θ * k 9 < θ * ceiling (k 2) (k 3) (k 4) (k 7)) ∧
      ¬ (Sensor.ratio k ≤ 6/5 ∨ turnoverTest k 35 ∨ removalTest k 1 1 35 (27/100) ∨
        stockTest k 1 1 35 (27/100) ∨ fastCycle k 1 1 35 (27/100)) := by
  obtain ⟨hk,hx,tx,hf⟩ := balances (R := 35) le_rfl
  refine ⟨abundant_regulator hk zero_le_one one_pos hx tx (by norm_num) hf
    (by norm_num) (by norm_num) (by norm_num [Sensor.ratio,rates,min_def])
    (by norm_num [rates]),by norm_num [state],?_,?_⟩
  · rintro ⟨G,L,hg,hl,h⟩
    norm_num [rates,loadRate,Sensor.ratio] at hg hl
    linarith
  norm_num [turnoverTest,removalTest,stockTest,fastCycle,stockRate,ceiling,loadRate,
    adpFraction,Sensor.ratio,rates,state,min_def,max_def]

theorem stable {R : ℝ} (hr : 35 ≤ R) : Cut.ClassGlobal (rates R) 1 1 R := by
  obtain ⟨hk,hx,tx,hf⟩ := balances hr
  apply abundant_regulator hk zero_le_one one_pos hx tx (by linarith) hf (by norm_num)
    (by linarith) _ (by norm_num [rates])
  have ht : 1 ≤ min (R / 35) (5 * 9.45 / 42) := le_min (by linarith) (by norm_num)
  exact le_trans (show Sensor.ratio (rates R) * 1 ≤ 2 * 1 by norm_num [Sensor.ratio,rates])
    (mul_le_mul_of_nonneg_left ht (by norm_num))

open Filter
open scoped Topology

theorem vanishing : Tendsto (fun R => (state R 6 + state R 7) / R) atTop (𝓝 0) := by
  simpa [state] using tendsto_const_nhds.div_atTop
    (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)
    (a := (925/100+1/5 : ℝ))

end ScaledFamily
end LeanTheory.CRN.Design.Critical.Damping
