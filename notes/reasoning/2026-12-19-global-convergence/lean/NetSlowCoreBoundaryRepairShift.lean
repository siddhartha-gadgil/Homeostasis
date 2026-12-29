import NetSlowCoreBoundaryRepairScore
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


theorem tax1 (v : Fin 9 → ℝ) : tax 1 v = 130*(v 0-v 1) := rfl
theorem tr0 (x : Minor) : tr 0 x = x := by rw [tr_apply,transform_id]
theorem one_eval (x : Minor) : (1 : Op) x = x := rfl

theorem diagonal (C : ℝ) (x y : Minor) (t : ℝ) :
    innerQ C (x+t • y) (x+t • y) =
      innerQ C x x + 2*t*innerQ C y x + t^2*innerQ C y y := by
  rw [mix_left,mix,mix,symmetric C x y]
  ring

theorem shift (C : ℝ) (P : Op) (k : Nine.Rates) (x : Minor) (t : ℝ) :
    slack C P k 1 (x+t • axis) =
      slack C P k 1 x + 2*t*innerQ C (P axis) (P (coreOp k x)) := by
  simp only [slack,tax1,energyQ,tr0,map_add,map_smul,fixed,kernel,smul_zero,add_zero,
    core_eval,map_sub,diagonal,isub,iscale]
  rw [mix_left]
  ring

theorem annihilate (hc : C ∈ Icc 1 4) (x : Minor) :
    innerQ C axis (coreOp (base C) x) = 0 := by
  by_contra h
  let t := (-1-slack C 1 (base C) 1 x)/(2*innerQ C axis (coreOp (base C) x))
  have e := gap_bound hc (x+t • axis)
  rw [shift,one_eval,one_eval,mul_comm 2 t,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)] at e
  have nn : 0 ≤ gap (x+t • axis) := by unfold gap Hex.mass; positivity
  linarith only [nn,e]

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.annihilate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
