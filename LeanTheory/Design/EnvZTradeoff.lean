/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGainConvergence

/-! # Exact Bernstein bounds for the competition and dilution tradeoff -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Bilinear upper bound for the norm of the two free-pool lower bounds. -/
def chord (z t : ℝ) :=
  (0.79233 * (1 - z) + 0.73106 * z) * (1 - t) + (0.78458 * (1 - z) + 0.71803 * z) * t

/-- Slack after clearing both free-pool denominators at the largest
allowed competition ratio and sensor abundance. -/
def gap (f t δ n : ℝ) :=
  let ρ := f + 1 / 30
  let B := poolWidth (6 / 5 - 9 * δ) δ ρ
  (f - t / 30) * (1 - ρ) - 1.011 *
    ((1 + δ) * (1 - ρ) * (B / 2 + share ρ t * (1 / 60 + B + 1 / 30)) +
    (f - t / 30) * (3 * (B + 1 / 30) / 2 + 1 / 60) + (1 + δ) * n * (B + ρ / 30))

-- Exact Bernstein expansions. The gap certificates set aside a positive
-- constant to allow the same proof on all faces of the closed square.
set_option maxHeartbeats 3000000 in
-- Expanding the exact rational polynomial identity by ring.
private theorem chord_sq (z t : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ t) (hv' : t ≤ 1) :
    0 < (chord z t)^2 - (1 / 5 + z / 10 - t / 30)^2 - (1 - (1 / 5 + z / 10 + 1 / 30))^2 := by
  have hz₁ := sub_nonneg.mpr hz'
  have hv₁ := sub_nonneg.mpr hv'
  rw [show (chord z t)^2 - (1 / 5 + z / 10 - t / 30)^2 - (1 - (1 / 5 + z / 10 + 1 / 30))^2 =
      1 / 1000000 +
      724601 / 90000000000 * (1 - z)^2 * (1 - t)^2 +
      365789641 / 22500000000 * z * (1 - z) * (1 - t)^2 +
      73781 / 22500000000 * z^2 * (1 - t)^2 +
      24037213 / 22500000000 * (1 - z)^2 * t * (1 - t) +
      1524078823 / 45000000000 * z * (1 - z) * t * (1 - t) +
      21490531 / 22500000000 * z^2 * t * (1 - t) +
      207469 / 22500000000 * (1 - z)^2 * t^2 +
      350793983 / 22500000000 * z * (1 - z) * t^2 +
      947281 / 90000000000 * z^2 * t^2 by
    unfold chord
    ring]
  positivity

set_option maxHeartbeats 3000000 in
-- Expanding the exact rational polynomial identity by ring.
private theorem gap_0 (z w : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ w) (hv' : w ≤ 1) :
    0 < gap (1 / 5 + z / 10) 0 (2 / 15 * w) (chord z 0) := by
  have hz₁ := sub_nonneg.mpr hz'
  have hv₁ := sub_nonneg.mpr hv'
  rw [show gap (1 / 5 + z / 10) 0 (2 / 15 * w) (chord z 0) =
      1 / 1000000 +
      171957901 / 90000000000 * (1 - z)^4 * (1 - w)^2 +
      64489639 / 1406250000 * z * (1 - z)^3 * (1 - w)^2 +
      3527022491 / 30000000000 * z^2 * (1 - z)^2 * (1 - w)^2 +
      4733977931 / 45000000000 * z^3 * (1 - z) * (1 - w)^2 +
      355283423 / 11250000000 * z^4 * (1 - w)^2 +
      550727549 / 168750000000 * (1 - z)^4 * w * (1 - w) +
      22927450483 / 337500000000 * z * (1 - z)^3 * w * (1 - w) +
      9336813709 / 56250000000 * z^2 * (1 - z)^2 * w * (1 - w) +
      47710728451 / 337500000000 * z^3 * (1 - z) * w * (1 - w) +
      6757920791 / 168750000000 * z^4 * w * (1 - w) +
      2410545331 / 810000000000 * (1 - z)^4 * w^2 +
      5277575899 / 202500000000 * z * (1 - z)^3 * w^2 +
      13699489781 / 270000000000 * z^2 * (1 - z)^2 * w^2 +
      14315977811 / 405000000000 * z^3 * (1 - z) * w^2 +
      48697223 / 6328125000 * z^4 * w^2 by
    unfold gap poolWidth share chord
    ring]
  positivity

set_option maxHeartbeats 3000000 in
-- Expanding the exact rational polynomial identity by ring.
private theorem gap_1 (z w : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ w) (hv' : w ≤ 1) :
    0 < gap (1 / 5 + z / 10) 1 (2 / 15 * w) (chord z 1) := by
  have hz₁ := sub_nonneg.mpr hz'
  have hv₁ := sub_nonneg.mpr hv'
  rw [show gap (1 / 5 + z / 10) 1 (2 / 15 * w) (chord z 1) =
      1 / 1000000 +
      6113189 / 135000000000 * (1 - z)^4 * (1 - w)^2 +
      2433140393 / 54000000000 * z * (1 - z)^3 * (1 - w)^2 +
      2806941881 / 22500000000 * z^2 * (1 - z)^2 * (1 - w)^2 +
      30952071061 / 270000000000 * z^3 * (1 - z) * (1 - w)^2 +
      2355561019 / 67500000000 * z^4 * (1 - w)^2 +
      37015861 / 253125000000 * (1 - z)^4 * w * (1 - w) +
      113275213 / 1582031250 * z * (1 - z)^3 * w * (1 - w) +
      65061072677 / 337500000000 * z^2 * (1 - z)^2 * w * (1 - w) +
      86844783389 / 506250000000 * z^3 * (1 - z) * w * (1 - w) +
      50868070123 / 1012500000000 * z^4 * w * (1 - w) +
      1883720219 / 1215000000000 * (1 - z)^4 * w^2 +
      2922147523 / 97200000000 * z * (1 - z)^3 * w^2 +
      3545945219 / 50625000000 * z^2 * (1 - z)^2 * w^2 +
      136526713771 / 2430000000000 * z^3 * (1 - z) * w^2 +
      556948669 / 37968750000 * z^4 * w^2 by
    unfold gap poolWidth share chord
    ring]
  positivity

set_option maxHeartbeats 1000000 in
-- Expanding the exact rational polynomial identity by ring.
/-- Uniform numerical slack over all occupancies, phosphorylation fractions
and dilution ratios in the experimental hypothesis. -/
theorem tradeoff (f t δ : ℝ) (hf : 1 / 5 ≤ f) (hf' : f ≤ 3 / 10)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 2 / 15) :
    ∃ n : ℝ, 0 ≤ n ∧ (f - t / 30)^2 + (1 - (f + 1 / 30))^2 ≤ n^2 ∧ 0 < gap f t δ n := by
  let z := 10 * (f - 1 / 5)
  let w := 15 * δ / 2
  have hz : 0 ≤ z := by unfold z; linarith
  have hz' : z ≤ 1 := by unfold z; linarith
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := by unfold w; linarith
  have h₀ := gap_0 z w hz hz' hw hw'
  have h₁ := gap_1 z w hz hz' hw hw'
  have h₂ := chord_sq z t hz hz' ht ht'
  rw [show 1 / 5 + z / 10 = f by unfold z; ring] at h₀ h₁ h₂
  rw [show 2 / 15 * w = δ by unfold w; ring] at h₀ h₁
  have hz₁ := sub_nonneg.mpr hz'
  have ht₁ := sub_nonneg.mpr ht'
  refine ⟨chord z t, by unfold chord; positivity, by linarith only [h₂], ?_⟩
  rw [show gap f t δ (chord z t) =
      (1 - t) * gap f 0 δ (chord z 0) + t * gap f 1 δ (chord z 1) by
    unfold gap share chord
    ring]
  rcases ht.eq_or_lt with h|h
  · rw [← h]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht₁ h₀.le) (mul_pos h h₁)

end LeanTheory.CRN.Design.Sensor
