/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowth

/-! # Equilibrium constraints for the six-dimensional growth Jacobian

The scalar elimination follows the draft in the growth-stability notes.
The final theorem derives all three bounds from the actual vector field,
including the zero growth case where the totals need not be prescribed.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.Jacobian

set_option maxHeartbeats 800000 in
-- Allow the high-degree polynomial identity that eliminates all seven balances.
/-- The equilibrium identity and three inequalities for the Jacobian at nonnegative dilution. -/
theorem bounds {A B C D F G I J L M N O m a z t p c y h : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hF : 0 < F) (hG : 0 < G) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O)
    (hm : 0 ≤ m) (ha : 0 < a)
    (e1 : L * a = (N + O + m) * h) (e2 : M * y = L * a)
    (e3 : B * z = (A + m) * a + m * h) (e4 : (D + F + m) * t = C * z)
    (e5 : J * c = (O + m) * h + m * y) (e6 : G * p = (I + J + m) * c)
    (e7 : F * t = (J + m) * c + m * p) :
    C * F * ((A + m) * (N + O + m) + m * L) * G * J * M =
      B * (D + F + m) * L * (G * (J + m) + m * (I + J + m)) * ((O + m) * M + m * (N + O + m)) ∧
    B * L * O ≤ C * ((A + m) * (N + O + m) + m * L) ∧
    B * (D + F + m) * L * O ≤ C * F * ((A + m) * (N + O + m) + m * L) ∧
    A * C * F * G * J * M ≤ B * (D + F + m) * L * (G * (J + m) + m * (I + J + m)) * (M + m) := by
  let U := D + F + m
  let T := N + O + m
  let W := (A + m) * T + m * L
  let V := G * (J + m) + m * (I + J + m)
  have hz : B * z * T = W * a := by
    unfold W
    linear_combination T * e3 - m * e1
  have ht : G * F * t = V * c := by
    unfold V
    linear_combination G * e7 + m * e6
  have hc : J * c * M * T = ((O + m) * M + m * T) * L * a := by
    linear_combination M * T * e5 - (O + m) * M * e1 + m * T * e2
  have eq : C * F * W * G * J * M = B * U * L * V * ((O + m) * M + m * T) := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination -C * F * G * J * M * hz - B * F * G * J * M * T * e4 +
      B * U * J * M * T * ht + B * U * V * hc
  have hU : 0 < U := by unfold U; positivity
  have hT : 0 < T := by unfold T; positivity
  have hV : 0 < V := by unfold V; positivity
  have lo : B * U * L * O ≤ C * F * W := by
    apply le_of_mul_le_mul_right _ (show 0 < G * J * M by positivity)
    conv_rhs => rw [← mul_assoc, ← mul_assoc, eq]
    change B * U * L * O * (G * J * M) ≤ _
    have hv : G * J ≤ V := by
      unfold V
      linarith only [mul_nonneg hG.le hm, mul_nonneg hm (show 0 ≤ I + J + m by positivity)]
    have ho : O * M ≤ (O + m) * M + m * T := by
      linarith only [mul_nonneg hm hM.le, mul_nonneg hm hT.le]
    calc
      _ = B * U * L * (G * J) * (O * M) := by ring
      _ ≤ _ := by gcongr
  refine ⟨eq,?_,lo,?_⟩
  · apply le_of_mul_le_mul_right _ hF
    unfold U at lo
    linarith only [lo,mul_nonneg (mul_pos (mul_pos hB hL) hO).le (add_nonneg hD.le hm)]
  · apply le_of_mul_le_mul_right _ hT
    change _ ≤ B * U * L * V * (M + m) * T
    have hw : A * T ≤ W := by unfold W; linarith only [mul_nonneg hm hL.le, mul_nonneg hm hT.le]
    have ho : (O + m) * M + m * T ≤ (M + m) * T := by
      unfold T; linarith only [mul_nonneg hN.le hM.le]
    calc
      _ = C * F * (A * T) * G * J * M := by ring
      _ ≤ C * F * W * G * J * M := by gcongr
      _ = _ := eq
      _ ≤ B * U * L * V * ((M + m) * T) := by gcongr
      _ = _ := by ring

/-- Every positive steady state obeys the restrictions used in the
Hurwitz certificate, for arbitrary positive rates and nonnegative dilution. -/
theorem equilibrium_bounds {k : Fin 11 → ℝ} {m E R : ℝ} {x : Fin 8 → ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : PositiveSteady k m E R x) :
    let G := k 5 * x 4
    let L := k 8 * x 6
    let M := k 8 * x 0
    let U := k 3 + k 4 + m
    let T := k 9 + k 10 + m
    let W := (k 0 + m) * T + m * L
    let V := G * (k 7 + m) + m * (k 6 + k 7 + m)
    k 2 * k 4 * W * G * k 7 * M = k 1 * U * L * V * ((k 10 + m) * M + m * T) ∧
    k 1 * L * k 10 ≤ k 2 * W ∧
    k 1 * U * L * k 10 ≤ k 2 * k 4 * W ∧
    k 0 * k 2 * k 4 * G * k 7 * M ≤ k 1 * U * L * V * (M + m) := by
  have h₀ := hx.2 0
  have h₂ := hx.2 2
  have h₃ := hx.2 3
  have h₅ := hx.2 5
  have h₆ := hx.2 6
  have h₇ := hx.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₆ h₇
  apply bounds (z := x 1) (t := x 2) (p := x 3) (c := x 5) (y := x 6) (h := x 7)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (mul_pos (hk 5) (hx.1 4)) (hk 6) (hk 7)
    (mul_pos (hk 8) (hx.1 6)) (mul_pos (hk 8) (hx.1 0)) (hk 9) (hk 10) hm (hx.1 0)
  · linarith only [h₇]
  · ring
  · linarith only [h₀,h₇]
  · linarith only [h₂]
  · linarith only [h₆,h₇]
  · linarith only [h₅]
  · linarith only [h₃,h₅]

end LeanTheory.CRN.Design.Growth.Jacobian
