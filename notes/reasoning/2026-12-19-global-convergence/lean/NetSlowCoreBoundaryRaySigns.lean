import NetSlowCoreBoundaryRays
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
local notation "K₀" => trialK
local notation "E₀" => trialE
local notation "R₀" => trialR
local notation "p₀" => trialP

def Ray.along (r : Ray) (x : Species) := sigma (J₀ x) (direction r.f)
def Ray.across (r : Ray) (x : Species) := sigma (J₀ x) (direction r.v)

set_option maxHeartbeats 1800000 in
theorem low_sign : lowRay.along p₀ < 0 ∧ 75 < lowRay.across p₀ + lowRay.along p₀ := by
  rw [Ray.along,Ray.across,sigma_direction _ lowRay.nf,sigma_direction _ lowRay.nv]
  simp only [rate,Binding.jac]
  norm_num [size,Fin.sum_univ_succ,lowRay,trialK,trialP,Binding.linear,Binding.A,
    Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U]

set_option maxHeartbeats 1800000 in
theorem high_sign : 0 < highRay.along p₀ ∧ 5 < highRay.across p₀ + highRay.along p₀ := by
  rw [Ray.along,Ray.across,sigma_direction _ highRay.nf,sigma_direction _ highRay.nv]
  simp only [rate,Binding.jac]
  norm_num [size,Fin.sum_univ_succ,highRay,trialK,trialP,Binding.linear,Binding.A,
    Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U]

end Rim
#print axioms Rim.low_sign
#print axioms Rim.high_sign
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
