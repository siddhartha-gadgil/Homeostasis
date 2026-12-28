import NetSlowCoreThinConeGraph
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


def coneBase (P : ℝ) := 32*P^6
def coneTop (P : ℝ) := coneBase P+4*P^2+2*P+1
def coneWeights (P : ℝ) : Fin 5 → ℝ :=
  ![coneBase P, coneBase P+4*P^2, coneBase P+4*P^2+2*P, coneTop P, 1]

theorem cone_weights (pp : 1 ≤ P) (i : Fin 5) :
    1 ≤ coneWeights P i ∧ coneWeights P i ≤ coneTop P := by
  have p := zero_lt_one.trans_le pp
  have b : 1 ≤ coneBase P := by
    unfold coneBase
    linarith only [one_le_pow₀ pp (n := 6)]
  fin_cases i <;> constructor <;> norm_num [coneWeights,coneTop] <;> linarith only [b,pp,sq_nonneg P]

theorem cone_size {ω : ℝ} (pp : 1 ≤ P) (dn : 0 ≤ D)
    (bd : ∀ i, |coneRow ω u i| ≤ coneWeights P i*D) :
    size u ≤ 7*coneTop P*D := by
  have b (i) := (bd i).trans (mul_le_mul_of_nonneg_right (cone_weights pp i).2 dn)
  have h : |u 7| ≤ coneTop P*D := b 0
  have a : |u 0+u 7| ≤ coneTop P*D := b 1
  have z : |u 0+u 7+u 1| ≤ coneTop P*D := b 2
  have t : |u 0+u 1+u 2+u 7| ≤ coneTop P*D := b 3
  have rows : |u 0| ≤ 2*coneTop P*D ∧ |u 1| ≤ 2*coneTop P*D ∧ |u 2| ≤ 2*coneTop P*D := by
    repeat' apply And.intro
    all_goals apply abs_le.mpr; constructor <;> linarith only [abs_le.mp h,abs_le.mp a,abs_le.mp z,abs_le.mp t]
  unfold size
  linarith only [h,rows]

#print axioms cone_size
end
end GlobalEnvZ.Crossing.Net.SlowCore
