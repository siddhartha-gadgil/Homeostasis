import NetSlowCoreAxisSupplySimple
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

theorem center_pools (d : Species) (ht : envzCons d = 0)
    (hw : t ≤ 1) (below : θ < 1) (mn : 0 ≤ M)
    (bd : ∀ j, |row k θ d j| ≤ Center.weight t j*M) :
    |Cut.total d| ≤ 2*M/(1-θ) ∧ |mobile d| ≤ 2*M/(1-θ) := by
  have b (j) : |row k θ d j| ≤ M := by
    apply (bd j).trans
    apply mul_le_of_le_one_left mn
    unfold Center.weight
    split
    · exact hw
    exact le_rfl
  have e : d 0+d 1+d 2+d 3+d 5+d 7 = 0 := congrFun ht 0
  have x : (1-θ)*Cut.total d = row k θ d 0-row k θ d 4 := by
    norm_num [row,Copy.lift,Copy.D,Copy.H]
    ring
  have y : (1-θ)*mobile d = row k θ d 0-row k θ d 3 := by
    norm_num [row,Copy.lift,Copy.T,mobile]
    linear_combination (1-θ)*e
  have aux (i) : |row k θ d 0-row k θ d i| ≤ 2*M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (b 0) (b i))
  have p := sub_pos.mpr below
  constructor <;> rw [le_div_iff₀ p,mul_comm,← abs_of_pos p,← abs_mul]
  · rw [x]; exact aux 4
  rw [y]; exact aux 3

#print axioms center_pools

end
end GlobalEnvZ.Crossing.Net.SlowCore
