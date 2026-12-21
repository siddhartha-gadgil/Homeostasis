/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenExcess

/-! # Realizing every pair of totals and every interior phosphorylation fraction -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def excessState (E R P u : ℝ) : State :=
  ![u,u,E-5*u,u,R - P-u,u,P-u,u]

def excessRates (E R P u : ℝ) : Fin 11 → ℝ :=
  let F := (P+3*u)/(E-5*u)
  ![2+F,4+F,(2*E+P-7*u)/u,1,F,(P+3*u)/(u*(R - P-u)),1,
    (P+u)/u,3/(P-u),1,1]

/-- A positive choice of the small complex concentration always exists. -/
theorem excess_small {E R P : ℝ} (hE : 0 < E) (hP : 0 < P) (hr : P < R) :
    ∃ u : ℝ, 0 < u ∧ 200 * u ≤ E ∧ 200 * u ≤ P ∧ 200 * u ≤ R - P ∧ 200 * P * u ≤ E * (R - P) := by
  let v := min E (min P (min (R - P) (E * (R - P)/P)))
  have hh := sub_pos.mpr hr
  have hv : 0 < v := lt_min hE (lt_min hP (lt_min hh (div_pos (mul_pos hE hh) hP)))
  have ha : v ≤ E := min_le_left _ _
  have hb : v ≤ min P (min (R - P) (E * (R - P)/P)) := min_le_right _ _
  obtain ⟨hc,hd⟩ := le_min_iff.mp hb
  obtain ⟨he,hf⟩ := le_min_iff.mp hd
  refine ⟨v / 200,by positivity,?_,?_,?_,?_⟩ <;>
    linarith only [ha,hc,he,(le_div_iff₀ hP).mp hf]

/-- The supply criterion includes every abundance and output pair for
a suitable choice of positive kinetics, even with faster ADP release. -/
theorem excess_family {E R P u : ℝ} (hu : 0 < u) (he : 200 * u ≤ E)
    (hp : 200 * u ≤ P) (hr : 200 * u ≤ R - P) (hd : 200 * P * u ≤ E * (R - P)) :
    let k := excessRates E R P u
    let x := excessState E R P u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 E R x ∧ Global k 1 E R ∧
    x 6 + x 7 = P ∧ k 3 + k 4 < k 0 ∧
    92 * cycleRate k 1 * E ≤ 100 * P ∧ 80 * (cycleRate k 1 * E - P) ≤ 3 * (R - P) := by
  intro k x
  have hE : 0 < E := by linarith
  have hP : 0 < P := by linarith
  have hR : 0 < R - P := by linarith
  have hz : 0 < R - P-u := by linarith
  have ht : 0 < E-5*u := by linarith
  have ha : 0 < 2*E+P-7*u := by linarith
  have hv : 0 < P-u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,excessRates] <;> positivity
  have hf := div_mul_cancel₀ (P+3*u) ht.ne'
  have hx : Growth.PositiveSteady k 1 E R x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,excessState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have hc := div_mul_cancel₀ (2*E+P-7*u) hu.ne'
    have hj := div_mul_cancel₀ (P+u) hu.ne'
    have hb := div_mul_cancel₀ (P+3*u) (mul_pos hu hz).ne'
    have hs := congrArg (fun t => t * u) (div_mul_cancel₀ 3 hv.ne')
    intro i
    fin_cases i <;> dsimp [x,excessState,k,excessRates] <;> linarith only [hc,hj,hb,hf,hs]
  have hi := cycle_balance hk zero_lt_one hx
  change cycleRate k 1 * (u + (E - 5*u)) = (P+3*u)/(E-5*u) * (E-5*u) at hi
  have hs : cycleRate k 1 * E - P = u * (3*E + 4*P) / (E - 4*u) := by
    rw [eq_div_iff (show E - 4*u ≠ 0 by linarith)]
    linarith only [congrArg (fun t => t * E) (hi.trans hf)]
  have hb : 80 * (cycleRate k 1 * E - P) ≤ 3 * (R - P) := by
    rw [hs,← mul_div_assoc,div_le_iff₀ (show 0 < E - 4*u by linarith)]
    linarith only [hd,mul_le_mul_of_nonneg_left hr hE.le,mul_le_mul_of_nonneg_right he hR.le,
      mul_pos hE hR]
  have hc : 92 * cycleRate k 1 * E ≤ 100 * P := by
    have ha : 92 * (cycleRate k 1 * E - P) ≤ 8 * P := by
      rw [hs,← mul_div_assoc,div_le_iff₀ (show 0 < E - 4*u by linarith)]
      linarith only [mul_le_mul_of_nonneg_left hp hE.le,mul_le_mul_of_nonneg_left he hP.le,
        mul_pos hE hP]
    linarith only [ha]
  have h₀ : x 6 + x 7 = P := by dsimp [x,excessState]; ring
  refine ⟨hk,hx,excess_global hk zero_lt_one hE hx ?_ ?_,h₀,?_,hc,hb⟩
  · linarith only [h₀,hb]
  · linarith only [h₀,hc]
  dsimp [k,excessRates]
  linarith

/-- Existence at every prescribed interior output, for suitable kinetics. -/
theorem realize_output {E R P : ℝ} (hE : 0 < E) (hP : 0 < P) (hr : P < R) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 E R x ∧ Global k 1 E R ∧ x 6 + x 7 = P ∧
      k 3 + k 4 < k 0 ∧ 92 * cycleRate k 1 * E ≤ 100 * P ∧
      80 * (cycleRate k 1 * E - P) ≤ 3 * (R - P) := by
  obtain ⟨u,hu,he,hp,h₁,h₂⟩ := excess_small hE hP hr
  exact ⟨_,_,excess_family hu he hp h₁ h₂⟩

end LeanTheory.CRN.Design.Critical.Driven
