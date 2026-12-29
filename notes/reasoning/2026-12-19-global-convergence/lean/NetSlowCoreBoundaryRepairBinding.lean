import NetSlowCoreBoundaryRepairReset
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
namespace Repair
variable {C b K : ℝ}


variable (P : Op)

set_option maxHeartbeats 2200000 in
theorem reset_p (hc : C ∈ Icc 1 4) : Reset (gauge C P) 3 (Binding.C-Binding.U) := by
  apply reset P hc _ _ 3 action3
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.C,Binding.U,
    smul_eq_mul,transform,map3] <;> ring

set_option maxHeartbeats 2200000 in
theorem reset_r (hc : C ∈ Icc 1 4) : Reset (gauge C P) 4 (Binding.C-Binding.U) := by
  apply reset P hc _ _ 6 action6
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.C,Binding.U,
    smul_eq_mul,transform,map6] <;> ring

set_option maxHeartbeats 2000000 in
theorem reset_a (hc : C ∈ Icc 1 4) : Reset (gauge C P) 0 (Binding.H-Binding.A) := by
  apply reset P hc _ _ 1 action1
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.H,Binding.A,
    smul_eq_mul,transform,map1] <;> ring

set_option maxHeartbeats 2000000 in
theorem reset_y (hc : C ∈ Icc 1 4) : Reset (gauge C P) 6 (Binding.H-Binding.A) := by
  apply reset P hc _ _ 2 action2
  intro u
  ext j
  fin_cases j <;> simp [minors,impulse,Hex.coord,Hex.wedge,Binding.H,Binding.A,
    smul_eq_mul,transform,map2] <;> ring


end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.reset_y
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
