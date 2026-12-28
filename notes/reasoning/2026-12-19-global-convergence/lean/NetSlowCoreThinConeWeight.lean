import NetSlowCoreThinConeCollapse
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


theorem transfer_weight {η : ℝ} (hk : ∀ i, 0 < k i) (pt : 0 < t)
    (pe : 0 < η) (sp : η = speed k E R)
    (a : 2*η ≤ g*t) (b : 16*η ≤ q) :
    ∃ w : ℝ, 0 < w ∧ (η = k 7 → 2*w ≤ t) ∧ (w ≤ t ∨ 2*w*k 5*(R+E) ≤ t*(k 6+k 7)) ∧
      k 7 ≤ g*w ∧ 8*t*k 7 ≤ q*w := by
  let w := t*k 7/(2*η)
  have h7 := hk 7
  have eq : 2*η*w=t*k 7 := by unfold w; field_simp
  have pw : 0 < w := by unfold w; positivity
  refine ⟨w,pw,?_,?_,?_,?_⟩
  · intro e
    rw [e] at eq
    apply le_of_mul_le_mul_left _ h7
    linarith only [eq]
  · unfold speed at sp
    rcases min_choice (k 7) (k 5*(R+E)*k 7/(k 6+k 7)) with h|h
    · left
      rw [sp.trans h] at eq
      apply le_of_mul_le_mul_left _ h7
      linarith only [eq,mul_pos pt h7]
    right
    have e := (eq_div_iff (add_pos (hk 6) h7).ne').mp (sp.trans h)
    apply le_of_mul_le_mul_left _ h7
    linear_combination -(2*w)*e + (k 6+k 7)*eq
  · apply le_of_mul_le_mul_left _ pe
    linarith only [mul_le_mul_of_nonneg_right a h7.le,congrArg (fun r => g*r) eq]
  linarith only [mul_le_mul_of_nonneg_right b pw.le,eq]

#print axioms transfer_weight
end
end GlobalEnvZ.Crossing.Net.SlowCore
