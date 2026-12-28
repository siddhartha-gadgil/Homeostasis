import NetSlowCoreBoundaryPulse
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def trialK : Nine.Rates := ![1,1,1,1,1,100,1,1,1,1,1]
def trialE : ℝ := 1401/10000
def trialR : ℝ := 126/25
def trialP : Species := ![1/25,1/25,1/50,1/10000,4,1/50,1,1/50]
def trialX : Species := ![0,0,1008*trialE/1009,trialE/1009,trialR,0,0,0]
def trialV : Species := ![-1,0,0,0,0,0,-1,1]


theorem trial_parameters :
    legal (trialK,0,trialE,trialR) ∧ Growth.PositiveSteady trialK 0 trialE trialR trialP ∧
    envzCons trialP = ![trialE,trialR] ∧ 30 * trialE ≤ trialR ∧
    (trialP 6 + trialP 7) / trialR ∈ Icc (1/5:ℝ) (3/10) ∧
    trialK 2 * trialK 4 / (trialK 1 * (trialK 3 + trialK 4)) = 1/2 := by
  refine ⟨⟨?_,le_rfl,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [trialK]
  · norm_num [trialE]
  · norm_num [trialR]
  · intro i; fin_cases i <;> norm_num [trialP]
  · intro i; fin_cases i <;> norm_num [trialP,trialK,envz_field]
  · ext i; fin_cases i <;> norm_num [envzCons,trialE,trialR,trialP]
  · norm_num [trialE,trialR]
  · norm_num [trialP,trialR]
  · norm_num [trialK]

theorem trial_mem : (trialX,direction trialV) ∈ liftSet trialK 0 trialE trialR (pool trialE trialR) := by
  have n : trialV ≠ 0 := by intro e; simpa [trialV] using congrFun e 0
  refine ⟨⟨?_,?_⟩,size_direction n,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [trialX,trialE,trialR]
  · ext i; fin_cases i <;> norm_num [trialX,trialE,trialR,envzCons]
  · have j : envzCons trialV = 0 := by ext i; fin_cases i <;> norm_num [trialV,envzCons]
    simp [direction,j]
  · norm_num [direction,trialV,Fin.sum_univ_succ,velocity,envz_field,trialX,trialK]

end Rim
#print axioms Rim.trial_parameters
#print axioms Rim.trial_mem
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
