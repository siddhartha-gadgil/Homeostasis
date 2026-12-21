/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZShareGlobal

/-! # Residence times and the transfer share at arbitrary nucleotide competition -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor

/-- Base time for phosphorylation and transfer. -/
def cycle (q : Chain) := (q.C + q.D + q.F) / (q.C * q.F) + 1 / q.J

/-- Additional time due to substrate capture and failed transfers. -/
def waiting (q : Chain) := (q.J + q.I) / (q.J * q.g)

/-- Exact time accounting in the potential equations. -/
theorem accounting {q : Chain} {O : ℝ} (l : Potential q O) :
    1 + l.p - l.rate / q.J = l.rate * waiting q ∧
    l.rate * (cycle q + waiting q) + (1 / competition q) * l.a = 1 ∧
    l.a = q.H * O / (q.A * q.K) + l.rate * ((q.K + q.H) / (q.A * q.K)) := by
  have hB := q.hB
  have hC := q.hC
  have hD := q.hD
  have hF := q.hF
  have hJ := q.hJ
  have hg := q.hg
  have hA := q.hA
  have hK := q.hK
  have he : 1 + l.p - l.rate / q.J = l.rate * waiting q := by
    unfold waiting
    field_simp
    linarith only [congrArg (fun z => q.g * z) l.exit,
      congrArg (fun z => (q.J + q.I) * z) l.transfer]
  refine ⟨he,?_,?_⟩
  · rw [mul_add,← he]
    unfold cycle competition
    field_simp
    linarith only [congrArg (fun z => (q.D + q.F) * q.J * z) l.free,
      congrArg (fun z => q.C * q.J * z) l.atp]
  · have h := l.adp
    field_simp at h ⊢
    linarith only [h]

/-- A scalar bound using an upper estimate for the deficit in ADP competition. -/
theorem time_bound (T W S P G c β r a e : ℝ)
    (hT : 0 < T) (hW : 0 ≤ W) (hS : 0 ≤ S) (hP : 0 ≤ P) (hG : 0 ≤ G) (hβ : 0 ≤ β)
    (hc : 1 ≤ 2 * β + c) (h : c * (S + P * W) + P * T + G ≤ 2 * T)
    (he : e ≤ r * G) (h₁ : r * (T + W) + β * a = 1) (h₂ : a = P + r * S) :
    a + e + 2 * (r * W) ≤ 2 := by
  let d := T + W + β * S
  have hd : 0 < d := by unfold d; positivity
  have ea : a * d = P * (T + W) + S := by
    unfold d
    linarith only [congrArg (fun z => z * S) h₁,congrArg (fun z => z * (T+W)) h₂]
  have er : r * d = 1 - β * P := by
    unfold d
    linarith only [h₁,congrArg (fun z => β * z) h₂]
  apply le_of_mul_le_mul_right _ hd
  have he' : e * d ≤ (1 - β * P) * G := by
    rw [← er]
    linarith only [mul_le_mul_of_nonneg_right he hd.le]
  rw [add_mul,add_mul,ea,mul_assoc 2,mul_right_comm r W d,er]
  unfold d
  linarith only [he',h,mul_le_mul_of_nonneg_right hc (show 0 ≤ S+P*W by positivity),
    mul_nonneg (mul_nonneg hβ hP) hG]

end LeanTheory.CRN.Design.Critical.Damping
