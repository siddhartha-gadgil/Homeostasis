/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenRelease

/-! # Arbitrarily strong nucleotide competition at high ATP occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

def releaseState (u : ℝ) : State :=
  ![500*u,5*u,1-512*u,u,25.55-u,u,9.45-5*u,5*u]

def releaseRates (u : ℝ) : Fin 11 → ℝ :=
  ![0.2,20.101,(1.00945+0.002*u+1.001*(1-512*u))/(5*u),1,
    (1.00945+0.002*u)/(1-512*u),(1.00945+1.001*u)/(u*(25.55-u)),1,1.00945/u,
    (1+5.005*u)/(500*u*(9.45-5*u)),1,0.2/u]

/-- Both the total sensor and the bound from ADP binding alone are too
large for the earlier test, even at the same output and removal flux. -/
theorem release_family {u : ℝ} (hu : 0 < u) (hu' : u ≤ 0.0001) :
    let k := releaseRates u
    let x := releaseState u
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 0.001 1 35 x ∧ Global k 0.001 1 35 ∧
      x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 1 ∧
      1.8 * x 0 < adpFraction k 0.001 35 ∧ 1.8 * x 0 < 1 ∧
      0.004 < Sensor.ratio k * u := by
  intro k x
  have ht : 0 < 1-512*u := by linarith
  have hy : 0 < 9.45-5*u := by linarith
  have hr : 0 < 25.55-u := by linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    fin_cases i <;> dsimp [k,releaseRates] <;> positivity
  have hf := div_mul_cancel₀ (1.00945+0.002*u) ht.ne'
  have ho := div_mul_cancel₀ 0.2 hu.ne'
  have hc := div_mul_cancel₀ (1.00945+0.002*u+1.001*(1-512*u)) (show 5*u ≠ 0 by positivity)
  have hx : Growth.PositiveSteady k 0.001 1 35 x := by
    constructor
    · intro i
      fin_cases i <;> dsimp [x,releaseState] <;> positivity
    unfold Growth.Steady
    rw [envz_field]
    have hs := div_mul_cancel₀ (1+5.005*u) (mul_pos (show 0 < 500*u by positivity) hy).ne'
    have hj := div_mul_cancel₀ 1.00945 hu.ne'
    have hb := div_mul_cancel₀ (1.00945+1.001*u) (mul_pos hu hr).ne'
    intro i
    fin_cases i <;> dsimp [x,releaseState,k,releaseRates] <;> linarith only [hs,hf,ho,hc,hj,hb]
  refine ⟨hk,hx,?_,?_,?_,?_,?_,?_⟩
  · apply release_rates hk (by norm_num) zero_lt_one hx
    · norm_num
    · dsimp [x,releaseState]; linarith
    · dsimp [x,releaseState]; linarith
    · dsimp [x,releaseState]; linarith
    left
    change (1.00945+0.002*u)/(1-512*u) ≤ 8 * 0.2
    rw [div_le_iff₀ ht]
    linarith
  · dsimp [x,releaseState]; ring
  · dsimp [x,releaseState,k,releaseRates]; linarith only [ho]
  · have hK := add_pos (add_pos (hk 9) (hk 10)) (by norm_num : (0:ℝ) < 0.001)
    have hL := mul_pos (hk 8) (by norm_num : (0:ℝ) < 35)
    apply lt_trans (b := 0.5)
    · dsimp [x,releaseState]; linarith
    apply (lt_div_iff₀ (add_pos (mul_pos (add_pos (hk 1) (by norm_num : (0:ℝ) < 0.001))
      (add_pos hK hL)) (mul_pos (hk 0) hK))).mpr
    rw [show k 0 = 0.2 by rfl,show k 1 = 20.101 by rfl]
    linarith only [hK,hL]
  · dsimp [x,releaseState]; linarith
  have hf' : 1 ≤ k 4 := by
    change 1 ≤ (1.00945+0.002*u)/(1-512*u)
    rw [le_div_iff₀ ht]
    linarith
  have hc' : 1 ≤ k 2 * (5*u) := by
    exact le_trans (by linarith only [ht,hu] : 1 ≤ 1.00945+0.002*u+1.001*(1-512*u)) hc.symm.le
  unfold Sensor.ratio
  rw [div_mul_eq_mul_div,lt_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4))),
    show k 1 = 20.101 by rfl,show k 3 = 1 by rfl]
  linarith only [hf',mul_le_mul_of_nonneg_right hc' (hk 4).le]

theorem release_unbounded (B : ℝ) :
    ∃ (k : Fin 11 → ℝ) (x : State), (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 0.001 1 35 x ∧
      Global k 0.001 1 35 ∧ x 6 + x 7 = 0.27 * 35 ∧ k 10 * x 7 = 1 ∧
      1.8 * x 0 < adpFraction k 0.001 35 ∧ 1.8 * x 0 < 1 ∧ B < Sensor.ratio k := by
  let u := 0.0001 / (1 + |B|)
  have hu : 0 < u := by unfold u; positivity
  have he : u * (1 + |B|) = 0.0001 := div_mul_cancel₀ _ (by positivity)
  have hh := mul_nonneg hu.le (abs_nonneg B)
  obtain ⟨hk,hx,hg,hp,ho,ha,ht,hc⟩ := release_family hu (by linarith only [he,hh])
  refine ⟨_,_,hk,hx,hg,hp,ho,ha,ht,?_⟩
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [he,hu,hc,mul_le_mul_of_nonneg_right (le_abs_self B) hu.le]

end LeanTheory.CRN.Design.Critical.Driven
