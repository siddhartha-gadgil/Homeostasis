import NetSlowCoreBoundaryMatched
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

def Ray.drift (r : Ray) (s : ℝ) : Pair :=
  let f := direction r.f
  let v := direction r.v
  let J := J₀ (r.state s)
  (F₀ (r.state s), J v - sigma J v • v - tilt f J v • f)

theorem Ray.factor (r : Ray) (s : ℝ) :
    cleared K₀ 0 E₀ R₀ (r.pair s) = s^2 • r.drift s := by
  let J := J₀ (r.state s)
  let v := direction r.v
  let f := direction r.f
  have a : tilt (F₀ (r.state s)) J v = s * tilt f J v := by
    rw [r.flow,tilt,tilt,map_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul,f]
    ring
  have b : size (F₀ (r.state s)) = s^2 := r.speed_eq s
  simp only [Ray.pair,cleared,Ray.drift,b]
  apply Prod.ext
  · rfl
  change s^2 • (J v - sigma J v • v) - tilt (F₀ (r.state s)) J v • F₀ (r.state s) =
    s^2 • (J v - sigma J v • v - tilt f J v • f)
  rw [a,r.flow]
  unfold f
  module

theorem Ray.state_cont (r : Ray) : Continuous r.state := by unfold Ray.state; fun_prop

theorem Ray.drift_cont (r : Ray) : Continuous r.drift := by
  have cv := (smooth_velocity K₀ 0 E₀ R₀).continuous
  have cj := (smooth_velocity K₀ 0 E₀ R₀).continuous_fderiv (by norm_num)
  have cr := r.state_cont
  unfold Ray.drift tilt sigma
  fun_prop

end Rim
#print axioms Rim.Ray.factor
#print axioms Rim.Ray.drift_cont
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
