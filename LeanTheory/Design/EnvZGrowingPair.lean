/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSparseExample

/-! # A stability test from two growing equilibria -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.GrowingPair

open Phase Sensor Damping


/-- Observations at fixed growth. Only the target needs a regulator total. -/
structure Reading where
  E : ℝ
  P : ℝ
  c : ℝ
  h : ℝ

def observe (E : ℝ) (x : State) : Reading := ⟨E,x 6 + x 7,x 5,x 7⟩

def Reading.free (x : Reading) := x.P - x.h

/-- Catalytic removal in units of growth. -/
def exitRate (x z : Reading) :=
  (x.P * z.c - z.P * x.c) / (x.c * z.h - z.c * x.h)

/-- Intercept after multiplying by the free output to clear its reciprocal. -/
def bound (x z : Reading) :=
  exitRate x z + ((x.E + x.free) * x.free / x.h - (z.E + z.free) * z.free / z.h) /
    (x.free - z.free)

def upper (k : Fin 11 → ℝ) (m : ℝ) :=
  (m + k 2 * (k 4 + m) / (k 3 + k 4 + m)) / k 1

variable {k : Fin 11 → ℝ} {m E R U V : ℝ} {x z : State}

theorem upper_strict (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    Sensor.ratio k < upper k m := by
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  unfold Sensor.ratio upper
  field_simp
  linarith only [mul_pos hm (mul_pos (add_pos h₃ h₄) (add_pos (add_pos h₃ h₄) hm)),
    mul_pos (mul_pos hm h₂) h₃]

theorem flux (hx : Growth.PositiveSteady k m E R x) :
    k 7 * x 5 = k 10 * x 7 + m * (x 6 + x 7) := by
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field] at h₆ h₇
  linarith

theorem exit_identity (hm : 0 < m) (hx : Growth.PositiveSteady k m E R x)
    (hz : Growth.PositiveSteady k m U V z) (hd : x 5 * z 7 ≠ z 5 * x 7) :
    exitRate (observe E x) (observe U z) = k 10 / m := by
  unfold exitRate
  simp only [observe]
  rw [div_eq_div_iff (sub_ne_zero.mpr hd) hm.ne']
  linarith only [congrArg (fun t => t * z 5) (flux hx),
    congrArg (fun t => t * x 5) (flux hz)]

/-- Combined sensor mass and transfer balance, before eliminating ADP occupancy. -/
theorem mass (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    m * (E + x 6) + k 10 * x 7 =
      m * x 0 + upper k m * ((k 0 + m) * x 0 + m * x 7) := by
  have ht : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E :=
    congrFun (equilibrium_totals hm x hx.2) 0
  have h₀ := hx.2 0
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  have h₇ := hx.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₇
  have hB : (k 0 + m) * x 0 + m * x 7 = k 1 * x 1 := by linarith only [h₀,h₇]
  have hF : k 2 * x 1 = (k 3 + k 4 + m) * x 2 := by linarith only [h₂]
  have h₁ := hk 1
  have hD := add_pos (add_pos (hk 3) (hk 4)) hm
  have he : upper k m * (k 1 * x 1) = m * x 1 + (k 4 + m) * x 2 := by
    unfold upper
    rw [← mul_assoc,div_mul_cancel₀ _ h₁.ne',add_mul,div_mul_eq_mul_div,
      show k 2 * (k 4 + m) * x 1 = (k 4 + m) * x 2 * (k 3 + k 4 + m) by
        linarith only [congrArg (fun t => t * (k 4 + m)) hF],mul_div_cancel_right₀ _ hD.ne']
  rw [hB,he]
  linarith only [h₃,h₅,flux hx,congrArg (fun t => m * t) ht]

/-- The slope depends only on growth and kinetics, even when both totals vary. -/
theorem line (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    (E + x 6) * x 6 / x 7 =
      (upper k m - k 10 / m) * x 6 +
      (m + upper k m * (k 0 + m)) * (k 9 + k 10 + m) / (m * k 8) := by
  have h₇ := hx.2 7
  norm_num [envz_field] at h₇
  have h₈ := hk 8
  have hh := hx.1 7
  field_simp
  linarith only [congrArg (fun t => t * x 6 * k 8) (mass hk hm hx),
    congrArg (fun t => (m + upper k m * (k 0 + m)) * t) h₇]

theorem bound_identity (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hd : x 5 * z 7 ≠ z 5 * x 7) (hy : x 6 ≠ z 6) :
    bound (observe E x) (observe U z) = upper k m := by
  unfold bound
  rw [exit_identity hm hx hz hd]
  simp only [Reading.free,observe,add_sub_cancel_right]
  rw [line hk hm hx,line hk hm hz,add_sub_add_right_eq_sub,← mul_sub,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy)]
  ring

/-- Stability based solely on aggregate observations at a common positive growth rate. -/
theorem growing_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hd : x 5 * z 7 ≠ z 5 * x 7) (hy : x 6 ≠ z 6)
    (hr : 35 * E ≤ R) (hl : 8.4 * E ≤ x 6 + x 7) (hu : x 6 + x 7 ≤ 0.30 * R)
    (ha : bound (observe E x) (observe U z) * E ≤ 2 * min (R / 35) (5 * (x 6 + x 7) / 42))
    (ho : 29 ≤ exitRate (observe E x) (observe U z)) : Cut.ClassGlobal k m E R := by
  rw [bound_identity hk hm hx hz hd hy] at ha
  rw [exit_identity hm hx hz hd,le_div_iff₀ hm] at ho
  exact abundant_regulator hk hm.le hE hx (equilibrium_totals hm x hx.2) hr rfl hl hu
    ((mul_le_mul_of_nonneg_right (upper_strict hk hm).le hE.le).trans ha)
    (by linarith only [ho,hk 9])

/-- The same two reference observations suffice for a different growth rate and
totals. Only the combined phosphorylated pool is needed at the target. -/
theorem calibrated_global (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hd : x 5 * z 7 ≠ z 5 * x 7) (hy : x 6 ≠ z 6)
    {n T W P : ℝ} {w : State} (hn : 0 ≤ n) (hT : 0 < T)
    (hw : Growth.PositiveSteady k n T W w) (tw : envzCons w = ![T, W])
    (hp : w 6 + w 7 = P) (hr : 35 * T ≤ W) (hu : P ≤ 0.30 * W)
    (htest : (8.4 * T ≤ P ∧ bound (observe E x) (observe U z) * T ≤
      2 * min (W / 35) (5 * P / 42) ∧ 29 * n ≤ m * exitRate (observe E x) (observe U z)) ∨
      (7 * T ≤ P ∧ bound (observe E x) (observe U z) * T ≤
      8 / 5 * min (W / 35) (P / 7) ∧ 35 * n ≤ m * exitRate (observe E x) (observe U z))) :
    Cut.ClassGlobal k n T W := by
  rw [bound_identity hk hm hx hz hd hy,exit_identity hm hx hz hd,
    mul_div_cancel₀ _ hm.ne'] at htest
  have ha := mul_le_mul_of_nonneg_right (upper_strict hk hm).le hT.le
  rcases htest with ⟨hl,hb,ho⟩|⟨hl,hb,ho⟩
  · exact abundant_regulator hk hn hT hw tw hr hp hl hu (ha.trans hb)
      (by linarith only [ho,hk 9])
  exact moderate_regulator hk hn hT hw tw hr hp hl hu (ha.trans hb)
    (by linarith only [ho,hk 9])

end LeanTheory.CRN.Design.Critical.GrowingPair
