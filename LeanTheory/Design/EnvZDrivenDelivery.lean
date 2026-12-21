/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenCycleFamily

/-! # Bounds on phosphate supply along complete trajectories -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}

/-- The effective stationary supply bound continues to hold on the core. -/
theorem core_supply (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hS : Core k m E R S) {x} (hx : x ∈ S) : k 4 * x 2 ≤ cycleRate k m * E := by
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (fun z => z 2) (by fun_prop)
    (fun _ _ h => hasDerivAt_pi.mp h 2)
  have he : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
  have hn := hS.nonneg v hv
  norm_num [velocity,envz_field] at hs
  have hd := add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm
  apply le_trans (mul_le_mul_of_nonneg_left hl (hk 4).le)
  unfold cycleRate
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [congrArg (fun t => k 4 * t) hs,mul_le_mul_of_nonneg_left
    (show v 1 + v 2 ≤ E by linarith only [he,hn 0,hn 3,hn 5,hn 7])
    (mul_pos (hk 2) (hk 4)).le]

/-- Supply bounds the total excursion away from free unphosphorylated OmpR. -/
theorem core_load (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hS : Core k m E R S) {x} (hx : x ∈ S) :
    m * (R - x 4) ≤ cycleRate k m * E := by
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (fun z => z 3 + z 5 + z 6 + z 7)
    (by fun_prop) (by
      intro g w hg
      have h := hasDerivAt_pi.mp hg
      exact (((h 3).add (h 5)).add (h 6)).add (h 7))
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  norm_num [velocity,envz_field] at hs
  linarith only [core_supply hk hm hS hv,hs,mul_nonneg (hk 10).le (hS.nonneg v hv 7),
    mul_le_mul_of_nonneg_left hl hm.le,mul_nonneg hm.le (hS.nonneg x hx 3),
    congrArg (fun t => m * t) hr]


/-- Bound free phosphate donor using the weighted donor pool. -/
theorem core_donor (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : ∀ x ∈ S, 0.8 * y 4 ≤ x 4) {x} (hx : x ∈ S) :
    let g := k 7 * (k 5 * y 4) / (k 5 * y 4 + k 6 + k 7 + m)
    (m + g) * x 3 ≤ 1.25 * cycleRate k m * E := by
  intro g
  let d := k 7 / (k 5 * y 4 + k 6 + k 7 + m)
  have hL := add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6)) (hk 7)) hm
  have hd : 0 < d := div_pos (hk 7) hL
  have hg : 0 < g := div_pos (mul_pos (hk 7) (mul_pos (hk 5) (hy.1 4))) hL
  have h₀ : d ≤ 1 := (div_le_one hL).mpr
    (by linarith only [mul_pos (hk 5) (hy.1 4),hk 6,hm])
  have h₁ : d * (k 5 * y 4 + k 6 + k 7 + m) = k 7 := div_mul_cancel₀ _ hL.ne'
  have h₂ : d * (k 5 * y 4) = g := div_mul_eq_mul_div _ _ _
  obtain ⟨v,hv,hl,hs⟩ := peak_linear hS hx (fun z => z 3 + z 5 - d * z 5)
    (by fun_prop) (by
      intro p w hp
      have h := hasDerivAt_pi.mp hp
      exact ((h 3).add (h 5)).sub ((h 5).const_mul d))
  norm_num [velocity,envz_field] at hs
  have hn := hS.nonneg v hv
  have hb : 0.8 * (m + g) * (v 3 + v 5) ≤ k 4 * v 2 := by
    linarith only [hs,congrArg (fun t => t * v 5) h₁,congrArg (fun t => t * v 3) h₂,
      congrArg (fun t => t * v 5) h₂,mul_le_mul_of_nonneg_left (hr v hv)
        (mul_nonneg (mul_pos hd (hk 5)).le (hn 3)),mul_nonneg hm.le (hn 3),
      mul_nonneg (add_pos hm hg).le (hn 5)]
  have hu : x 3 ≤ v 3 + v 5 := by
    linarith only [hl,mul_le_mul_of_nonneg_right h₀ (hS.nonneg x hx 5),mul_nonneg hd.le (hn 5)]
  linarith only [hb,core_supply hk hm hS hv,mul_le_mul_of_nonneg_left hu (add_pos hm hg).le]

end LeanTheory.CRN.Design.Critical.Driven
