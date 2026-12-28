import NetSlowCoreBoundaryTrial
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

local notation "F₀" => velocity trialK 0 trialE trialR
local notation "J₀" => fderiv ℝ F₀
local notation "X₀" => trialX
local notation "U₀" => (trialX,direction trialV)

def trialPulse : Species :=
  ![0,1008*trialE/1009,-2016*trialE/1009,504*trialE/1009,-504*trialE/1009,504*trialE/1009,0,0]

theorem trial_velocity : F₀ X₀ = trialPulse := by
  ext i
  fin_cases i <;> norm_num [velocity,envz_field,trialX,trialPulse,trialK,trialE,trialR]

set_option maxHeartbeats 1600000 in
theorem trial_long : 2 * speed trialK 0 trialE trialR U₀ <
    longitudinal trialK 0 trialE trialR X₀ := by
  simp only [speed,longitudinal,trial_velocity,sigma,Binding.jac]
  norm_num [size,Fin.sum_univ_succ,trialPulse,trialK,trialX,trialR,trialE,
    Binding.linear,Binding.A,Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U]

set_option maxHeartbeats 1000000 in
theorem trial_instant : instant trialK 0 trialE trialR U₀ = -2 := by
  have n : trialV ≠ 0 := by intro e; simpa [trialV] using congrFun e 0
  simp only [instant,sigma_direction _ n,rate,Binding.jac]
  norm_num [size,Fin.sum_univ_succ,trialV,trialK,trialX,trialR,trialE,
    Binding.linear,Binding.A,Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U]

end Rim
#print axioms Rim.trial_long
#print axioms Rim.trial_instant
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
