import NetSlowCoreBoundarySpeedSafe
import VariationBinding
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Binding
def free (E R : ℝ) : Species := ![0,E,0,0,R,0,0,0]
def probe : Species := ![-1,-1,-1,1,-2,2,0,0]
def pulse (k : Nine.Rates) : Species := ![k 1,-(k 1+k 2),k 2,0,0,0,0,0]


theorem free_velocity : velocity k m E R (free E R) = E • pulse k := by
  ext i
  fin_cases i <;> simp [free,velocity,envz_field,pulse] <;> ring

theorem probe_mem (he : 0 < E) (hr : 0 < R) :
    (free E R,direction probe) ∈ liftSet k m E R (pool E R) := by
  have n : probe ≠ 0 := by intro e; simpa [probe] using congrFun e 0
  refine ⟨⟨?_,?_⟩,size_direction n,?_,?_⟩
  · intro i
    fin_cases i <;> simp [free,he.le,hr.le]
  · ext i
    fin_cases i <;> simp [free,envzCons]
  · have j : envzCons probe = 0 := by ext i; fin_cases i <;> norm_num [probe,envzCons]
    simp [direction,j]
  · simp only [free_velocity,direction,Pi.smul_apply,smul_eq_mul]
    simp [pulse,probe,Fin.sum_univ_succ]
    ring

set_option maxHeartbeats 800000 in
theorem probe_growth :
    sigma (fderiv ℝ (velocity k m E R) (free E R)) probe =
      3*k 5*R - 2*k 4 - 6*(k 6+k 7) - 12*m := by
  unfold sigma
  rw [jac]
  simp [free,probe,Binding.linear,Binding.A,Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U,Fin.sum_univ_succ]
  ring

end Rim
#print axioms Rim.probe_growth
#print axioms Rim.probe_mem
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
