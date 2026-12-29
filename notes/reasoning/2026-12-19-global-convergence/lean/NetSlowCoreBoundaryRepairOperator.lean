import NetSlowCoreBoundaryRepairField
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

def pack (f : Minor → Minor)
    (add : ∀ x y (t : ℝ), f (x+t • y) = f x+t • f y) : Op :=
  LinearMap.toContinuousLinearMap ({
    toFun := f
    map_add' := fun x y => by simpa using add x y (1:ℝ)
    map_smul' := by
      intro t y
      have e : f 0 = 0 := by simpa using add 0 0 (1:ℝ)
      simpa [e] using add 0 y t } : Minor →ₗ[ℝ] Minor)

def tr (i : Fin 9) : Op := pack (transform i) (transform_line i)

set_option maxHeartbeats 2500000 in
def op (k : Nine.Rates) : Op := pack (flow k) (by
  intro x y t
  ext i
  fin_cases i <;> simp [flow,smul_eq_mul] <;> ring)

theorem op_apply (k : Nine.Rates) (x : Minor) : op k x = flow k x := rfl
theorem tr_apply (i : Fin 9) (x : Minor) : tr i x = transform i x := rfl

theorem op_cont : Continuous op := by
  apply continuous_clm_apply.mpr
  intro x
  rw [show (fun k => op k x) = fun k => flow k x from rfl]
  apply continuous_pi
  intro i
  fin_cases i <;> simp [flow] <;> fun_prop

set_option maxHeartbeats 1500000 in
theorem center (C b K : ℝ) (x : Minor) :
    op (Wide.rates C b K) x = compound C 0 0 x := by
  ext i
  fin_cases i <;> simp [op_apply,flow,Wide.rates,compound] <;> ring

theorem idemp (x : Minor) : tr 1 (tr 1 x) = tr 1 x := by
  ext i
  fin_cases i <;> simp [tr_apply,transform,map1]

theorem fixed : tr 1 axis = axis := by
  ext i; fin_cases i <;> norm_num [tr_apply,transform,map1,axis]

theorem kernel (k : Nine.Rates) : tr 1 (op k axis) = 0 := by
  ext i
  fin_cases i <;> simp [op_apply,flow,tr_apply,transform,map1,axis]

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.kernel
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
