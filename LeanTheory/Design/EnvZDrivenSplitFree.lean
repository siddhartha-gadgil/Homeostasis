/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenNearFamily

/-! # A test independent of the free and ATP-bound EnvZ split -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

/-- Neither free EnvZ nor ATP-bound EnvZ needs its own bound. -/
theorem partition_free {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hp : y 6 + y 7 ≤ 0.30 * R)
    (hc : 34 * y 7 + 350 * (y 3 + y 5) ≤ y 0) : Global k m E R := by
  rcases le_total (20 * (y 3 + y 5)) (y 1 + y 2) with h|h
  · apply stimulated_cascade hk hm hE hy hr hl hp h
    linarith only [hc,hy.1 3,hy.1 5]
  apply near_global hk hm hE hy hr hl hp
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  linarith only [he,h,hc,hy.1 7]

end LeanTheory.CRN.Design.Critical.Driven
