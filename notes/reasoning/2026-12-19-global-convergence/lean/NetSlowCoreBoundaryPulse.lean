import NetSlowCoreBoundaryAreaProbe
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
def loss (k : Nine.Rates) :=
  (k 0+k 1+k 2)*k 1*(2*k 1+k 2) + (k 3+k 1+k 2)*k 2*(k 1+2*k 2) + k 4*k 2^2


theorem pulse_speed : speed k m E R (free E R, direction probe) = E^2 * size (pulse k) := by
  simp only [speed,size,free_velocity,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

set_option maxHeartbeats 800000 in
theorem pulse_loss : longitudinal k m E R (free E R) =
    -(E^2 * (loss k + m * size (pulse k))) := by
  unfold longitudinal sigma
  rw [free_velocity,Binding.jac]
  simp [free,pulse,Binding.linear,Binding.A,Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U,
    Fin.sum_univ_succ,loss,size]
  ring

theorem free_area (c : ℝ) :
    speed k m E R (free E R,direction probe) * instant k m E R (free E R,direction probe) +
      c * longitudinal k m E R (free E R) =
    E^2 * (size (pulse k) * ((3*k 5*R - 2*k 4 - 6*(k 6+k 7))/12 - (1+c)*m) - c * loss k) := by
  have n : probe ≠ 0 := by intro e; simpa [probe] using congrFun e 0
  have l : size probe = 12 := by norm_num [size,probe,Fin.sum_univ_succ]
  rw [pulse_speed,pulse_loss]
  simp only [instant,sigma_direction _ n,rate,l]
  rw [show (∑ i, probe i * fderiv ℝ (velocity k m E R) (free E R) probe i) =
    3*k 5*R - 2*k 4 - 6*(k 6+k 7) - 12*m from probe_growth]
  ring

end Rim
#print axioms Rim.free_area
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
