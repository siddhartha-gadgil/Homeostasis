/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZResidenceGlobal
public import LeanTheory.Design.EnvZScarceSensor

/-! # An ADP return criterion valid down to zero growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Filters

open Phase Sensor Set

variable {k : Fin 11 → ℝ} {m E R f v t p c : ℝ} {x : State}

/-- The first estimate on each free pool supplies the substrate floor
needed to prove a sharper estimate on the same invariant set. -/
theorem return_class (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (ha : Sensor.ratio k ≤ 5) (hd : loadRate m E R f ≤ k 9)
    (hv : 0 < v) (h : ReturnBound k (13 / 30 * R) v t p c)
    (hw : 2 * Sensor.ratio k * (k 0 + m) * E ≤ (11 * R / 150 - E) * (m + v)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have ha' := mul_le_mul_of_nonneg_right ha hE.le
  have hs : Sensor.ratio k * E ≤ x 6 := by
    linarith only [ha',he,hR,hf,mul_le_mul_of_nonneg_right hf₀ hr.le,
      hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hp : 13 / 30 * R + (2 + Sensor.ratio k) * E ≤ x 4 := by
    linarith only [ha',he,ht,hR,hf,mul_le_mul_of_nonneg_right hf₁ hr.le,
      hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hat := return_attractor hk hm hE hx tx hR hf hf₀ hf₁ hs hd (.inr hp) hv h hw
  apply Cut.class_global hk hE hr hm
  · intro hm'
    have h₀ := drift (m := m) (E := E) (R := R) hk x
    rw [show velocity k m E R x = 0 from funext hx.2,hm',zero_mul,add_zero,
      show W k 0 = 0 by simp [W]] at h₀
    have heq := (mul_eq_zero.mp h₀.symm).resolve_left (mul_pos (coeff hk).2.2.2 (hx.1 0)).ne'
    linarith [hx.1 4,hx.1 5,hx.1 7]
  intro S hS hb a ha b hb'
  exact (hat S hS hb a ha).trans (hat S hS hb b hb').symm

/-- Growth enters through the replacement load and an additive
contribution to the required rate of return. -/
def fastCycle (k : Fin 11 → ℝ) (m E R f : ℝ) : Prop :=
  let q := 2 * Sensor.ratio k * (k 0 + m)
  Sensor.ratio k ≤ 5 ∧ loadRate m E R f ≤ k 9 ∧
    q + 3 / 20 * k 2 ≤ k 1 ∧ 23 * q ≤ k 4 ∧ 51 * q ≤ k 5 * R ∧ 21 * q + k 6 ≤ k 7

theorem fast_cycle_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (h : fastCycle k m E R f) : Cut.ClassGlobal k m E R := by
  let q := 2 * Sensor.ratio k * (k 0 + m)
  have hq : 0 < q := mul_pos (mul_pos (by norm_num) (coeff hk).1)
    (add_pos_of_pos_of_nonneg (hk 0) hm)
  obtain ⟨ha,hd,hb,ht,hp,hc⟩ := h
  have hu : ReturnBound k (13 / 30 * R) q (23/20) (11/10) (21/20) := by
    unfold q
    refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;>
      linarith only [hb,ht,hp,hc,hk 3,hq]
  apply return_class hk hm hE hx tx hR hf hf₀ hf₁ ha hd hq hu
  change q * E ≤ _
  exact mul_le_mul (by linarith : q ≤ m + q) (by linarith : E ≤ 11 * R / 150 - E)
    hE.le (by linarith) |>.trans_eq (mul_comm _ _)


def closedRates : Fin 11 → ℝ :=
  ![3, 1068, 2001, 1, 2000, 800400/9599, 1, 2000, 6000/5251, 10, 50]

def closedState : State :=
  ![89/100, 1/400, 1/400, 1/400, 9599/400, 1/400, 59/10, 1/10]

theorem closed_balances :
    (∀ i, 0 < closedRates i) ∧ Growth.PositiveSteady closedRates 0 1 30 closedState ∧
      envzCons closedState = ![1, 30] ∧ closedState 6 + closedState 7 = 1 / 5 * 30 ∧
      fastCycle closedRates 0 1 30 (1/5) := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [closedRates]
  · intro i
    fin_cases i <;> norm_num [closedState]
  · unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [closedRates,closedState]
  · funext i
    fin_cases i <;> norm_num [envzCons,closedState]
  · norm_num [closedState]
  · norm_num [fastCycle,Sensor.ratio,loadRate,closedRates]

theorem closed_strict :
    let k := closedRates
    Cut.ClassGlobal k 0 1 30 ∧
      ¬ (Sensor.ratio k ≤ 6 / 5 ∨ turnoverTest k 30 ∨ removalTest k 0 1 30 (1/5)) := by
  obtain ⟨hk,hx,tx,hf,hr⟩ := closed_balances
  refine ⟨fast_cycle_global hk le_rfl one_pos hx tx (by norm_num) hf (by norm_num)
    (by norm_num) hr,?_⟩
  norm_num [turnoverTest,removalTest,ceiling,loadRate,Sensor.ratio,closedRates,max_def]

end LeanTheory.CRN.Design.Critical.Filters
