import NetSlowCoreBoundaryOrbitReset
import NetSlowCoreBoundaryOrbitAction1
import NetSlowCoreBoundaryOrbitAction2
import NetSlowCoreBoundaryOrbitAction3
import NetSlowCoreBoundaryOrbitAction6
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric

variable {C : ℝ}

set_option maxHeartbeats 2200000 in
theorem reset_p (hc : C ∈ Icc 1 4) : Reset (gauge C) 3 (Binding.C-Binding.U) := by
  apply reset hc _ _ 3 action3
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.C,Binding.U,
    smul_eq_mul,transform,map3] <;> ring

set_option maxHeartbeats 2200000 in
theorem reset_r (hc : C ∈ Icc 1 4) : Reset (gauge C) 4 (Binding.C-Binding.U) := by
  apply reset hc _ _ 6 action6
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.C,Binding.U,
    smul_eq_mul,transform,map6] <;> ring

set_option maxHeartbeats 2000000 in
theorem reset_a (hc : C ∈ Icc 1 4) : Reset (gauge C) 0 (Binding.H-Binding.A) := by
  apply reset hc _ _ 1 action1
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.H,Binding.A,
    smul_eq_mul,transform,map1] <;> ring

set_option maxHeartbeats 2000000 in
theorem reset_y (hc : C ∈ Icc 1 4) : Reset (gauge C) 6 (Binding.H-Binding.A) := by
  apply reset hc _ _ 2 action2
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.H,Binding.A,
    smul_eq_mul,transform,map2] <;> ring

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.reset_p
#print axioms Rim.OrbitMetric.reset_r
#print axioms Rim.OrbitMetric.reset_a
#print axioms Rim.OrbitMetric.reset_y
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
