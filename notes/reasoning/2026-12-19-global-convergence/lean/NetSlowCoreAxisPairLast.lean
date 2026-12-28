import NetSlowCoreAxisPairError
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


open Critical.Copy
variable {ν δ : ℝ}

theorem pair_first (k : Nine.Rates) (g b D : ℝ) (X : Copy.Rows) (i : Copy.Row) (hi : i ≠ 5) :
    Copy.flow k g b D 0 X i = Center.field k 1 0 0 X i := by
  fin_cases i <;> norm_num [Copy.flow,Center.field] at *

theorem pair_last (hk : ∀ i, 0 < k i) (pg : 0 ≤ g) (pb : 0 ≤ b)
    (X : Copy.Rows) (bd : |D| ≤ ε) (cost : |y-Copy.flow k g b D 0 X 5| ≤ ε)
    (ss : |s| = 1) (a : s*X 5 ≤ s*X 0) (t : s*X 5+ε ≤ s*X 3)
    (h : s*X 5+ε ≤ s*X 4) : -ε ≤ s*y := by
  have z : |s*D| ≤ ε := by rw [abs_mul,ss,one_mul]; exact bd
  have f : 0 ≤ s*Copy.flow k g b D 0 X 5 := by
    norm_num [Copy.flow]
    linarith only [mul_le_mul_of_nonneg_left a (hk 6).le,
      mul_le_mul_of_nonneg_left t pg,mul_le_mul_of_nonneg_left h pb,
      mul_le_mul_of_nonneg_left (abs_le.mp z).2 pb,
      mul_nonneg pg ((abs_nonneg _).trans bd)]
  have c : |s*(y-Copy.flow k g b D 0 X 5)| ≤ ε := by rw [abs_mul,ss,one_mul]; exact cost
  linarith only [f,(abs_le.mp c).1]

#print axioms pair_first
#print axioms pair_last
end
end GlobalEnvZ.Crossing.Net.SlowCore
