import NetSlowCoreStockGlobal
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

def pairRates (i j : ℝ) : Nine.Rates := ![1,1,1,1,1,1,i,j,1,1,1]

def pairState (i j : ℝ) : Species := ![2,2,1,1+i/j,1,1/j,1,1]

theorem pair_pos {i j : ℝ} (pi : 0 < i) (pj : 0 < j) : ∀ a, 0 < pairRates i j a := by
  intro a
  fin_cases a <;> simp [pairRates,pi,pj]

set_option maxHeartbeats 1200000 in
theorem pair_pool {i j : ℝ} (pi : 0 < i) (pj : 0 < j) :
    pairState i j ∈ pool (7+i/j+1/j) (3+1/j) := by
  constructor
  · intro a
    fin_cases a <;> simp [pairState] <;> positivity
  funext a
  fin_cases a
  · change (2:ℝ)+2+1+(1+i/j)+1/j+1 = 7+i/j+1/j
    ring
  change (1:ℝ)+1/j+1+1 = 3+1/j
  ring

set_option maxHeartbeats 1200000 in
theorem pair_eq {i j : ℝ} (pj : 0 < j) :
    velocity (pairRates i j) 0 E R (pairState i j) = 0 := by
  funext a
  fin_cases a <;> simp [velocity,envz_field,pairState,pairRates] <;> field_simp <;> ring

theorem pair_cap {i j : ℝ} (pj : 0 < j) :
    stockCap (pairRates i j) 0 E (pairState i j) = 55+378*j := by
  norm_num [stockCap,stockAt,pairState,pairRates,stock,mobile,Growth.Y,envzACRValue,
    Cut.factor,Sensor.ratio,Critical.β,min_def]
  field_simp
  ring

#print axioms pair_eq
#print axioms pair_cap

end
end GlobalEnvZ.Crossing.Net.SlowCore
