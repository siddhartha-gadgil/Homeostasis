import NetSlowCorePeakDrift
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


theorem clip_scalar {X : ℝ} (pn : 0 < N) (pp : 0 < P) (pe : 0 < ε)
    (big : 6*C ≤ ε*P) (bx : |X| ≤ 1) (nx : 0 ≤ P+N*X)
    (ny : -C ≤ N*Y) (r : |(P+N*X)*Y| ≤ C) :
    0 ≤ X+min 2 (P/N) ∧ -(ε/2) ≤ Y ∧ (X+min 2 (P/N))*Y ≤ ε := by
  obtain ⟨l,h⟩ := abs_le.mp bx
  obtain ⟨lo,hi⟩ := abs_le.mp r
  rcases le_total P (2*N) with a|a
  · rw [min_eq_right ((div_le_iff₀ pn).mpr a)]
    refine ⟨?_,?_,?_⟩
    · apply nonneg_of_mul_nonneg_right _ pn
      rw [mul_add,mul_div_cancel₀ _ pn.ne']
      linarith
    · apply le_of_mul_le_mul_left _ pn
      linarith only [ny,big,mul_le_mul_of_nonneg_left a pe.le,mul_pos pn pe]
    apply le_of_mul_le_mul_left _ pn
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ pn.ne']
    linarith only [hi,big,mul_le_mul_of_nonneg_left a pe.le,mul_pos pn pe]
  rw [min_eq_left ((le_div_iff₀ pn).mpr a)]
  have t : P/2 ≤ P+N*X := by linarith only [a,mul_le_mul_of_nonneg_left l pn.le]
  have f : 0 < P+N*X := by linarith
  have g : Y ≤ ε/3 := by
    apply le_of_mul_le_mul_left _ f
    linarith only [hi,big,mul_le_mul_of_nonneg_left t pe.le]
  have z : 0 ≤ X+2 := by linarith
  refine ⟨z,?_,?_⟩
  · apply le_of_mul_le_mul_left _ f
    linarith only [lo,big,mul_le_mul_of_nonneg_left t pe.le,mul_pos pe pp]
  linarith only [mul_le_mul_of_nonneg_left g z,mul_le_mul_of_nonneg_left h pe.le]

#print axioms clip_scalar

end
end GlobalEnvZ.Crossing.Net.SlowCore
