/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowingPair

/-! # An exact pair at fixed sensor total and positive growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.GrowingPair

open Phase Sensor Damping


def kinetics : Fin 11 → ℝ :=
  ![48,100,160.5,1,158.5,3130/1527,1,154.5,128/37,1,30]

def target : State := ![0.2,0.1,0.1,0.3,25.45,0.1,9.25,0.2]

def reference : State :=
  ![2250/26179,4455/104716,4455/104716,514573/688452,1905120321/483698620,
    1247623/32357244,37/8,1125/26179]

def total : ℝ := 1439437106683891/166501641168120

theorem pair_balances : (∀ i, 0 < kinetics i) ∧
    Growth.PositiveSteady kinetics 1 1 35 target ∧
    Growth.PositiveSteady kinetics 1 1 total reference := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [kinetics]
  · intro i
    fin_cases i <;> norm_num [target]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [target,kinetics]
  · intro i
    fin_cases i <;> norm_num [reference]
  unfold Growth.Steady
  rw [envz_field]
  intro i
  fin_cases i <;> norm_num [reference,kinetics,total]

/-- Only the regulator total changes. The target lies at 27 percent phosphorylation. -/
theorem pair_test :
    bound (observe 1 target) (observe 1 reference) = 1.605 ∧
    exitRate (observe 1 target) (observe 1 reference) = 30 ∧
    target 6 + target 7 = 0.27 * 35 ∧ Cut.ClassGlobal kinetics 1 1 35 := by
  obtain ⟨hk,hx,hz⟩ := pair_balances
  have hd : target 5 * reference 7 ≠ reference 5 * target 7 := by
    norm_num [target,reference]
  have hy : target 6 ≠ reference 6 := by norm_num [target,reference]
  have hb := bound_identity hk zero_lt_one hx hz hd hy
  have ho := exit_identity zero_lt_one hx hz hd
  norm_num [kinetics,upper] at hb ho
  refine ⟨by norm_num [hb],ho,by norm_num [target],?_⟩
  apply growing_global hk zero_lt_one one_pos hx hz hd hy
  all_goals norm_num [hb,ho]
  all_goals norm_num [target]

end LeanTheory.CRN.Design.Critical.GrowingPair
