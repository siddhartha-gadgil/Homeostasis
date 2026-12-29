import NetSlowCoreBoundaryRepairPair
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

def base (C : ℝ) := Wide.rates C 1 1
def energyQ (C : ℝ) (P : Op) (i : Fin 9) (x : Minor) :=
  innerQ C (P (tr i x)) (P (tr i x))

def slack (C : ℝ) (P : Op) (k : Nine.Rates) (i : Fin 9) (x : Minor) :=
  tax i (fun j => energyQ C P j x) - 200*innerQ C (P (tr i x)) (P (tr i (op k x)))

theorem base_slack (C : ℝ) (i : Fin 9) (x : Minor) :
    slack C 1 (base C) i x =
    tax i (fun j => sizeQ C j x) - 200*family C i x (compound C 0 0 x) := by
  simp only [slack,energyQ,show ∀ y : Minor, (1 : Op) y = y from fun _ => rfl,pull_inner,sizeQ,base,center]

theorem gap_bound (hc : C ∈ Icc 1 4) (x : Minor) :
    gap x ≤ slack C 1 (base C) 1 x := by
  rw [base_slack]
  have h (j) (r : ℝ) (pr : 0 ≤ r) := mul_le_mul_of_nonneg_left (stronger j x) pr
  have nn : 0 ≤ gap x := by unfold gap Hex.mass; positivity
  have e := mul_nonneg (sq_nonneg (2*C-5)) nn
  have a := sub_nonneg.mpr hc.1
  have b := sub_nonneg.mpr hc.2
  linarith only [nn,e,blend 1 x C,h 0 ((4-C)^3) (by positivity),
    h 1 ((4-C)^2*(C-1)) (by positivity),h 2 ((4-C)*(C-1)^2) (by positivity),
    h 3 ((C-1)^3) (by positivity)]

def coreOp (k : Nine.Rates) : Op :=
  (130:ℝ) • (1-tr 1) - (100:ℝ) • (tr 1 * op k)
def pin : Op := pack (fun x => x 13 • axis) (by
  intro x y t
  simp [Pi.add_apply,smul_eq_mul,add_smul,mul_smul])
def bridge (k : Nine.Rates) := coreOp k + pin

theorem core_eval (k : Nine.Rates) (x : Minor) :
    coreOp k x = (130:ℝ) • (x-tr 1 x) - (100:ℝ) • tr 1 (op k x) := rfl

theorem pin_eval (x : Minor) : pin x = x 13 • axis := rfl

theorem core_axis (k : Nine.Rates) : coreOp k axis = 0 := by
  rw [core_eval,fixed,kernel]
  simp

theorem bridge_axis (k : Nine.Rates) : bridge k axis = axis := by
  change coreOp k axis + pin axis = axis
  rw [core_axis,pin_eval,show axis 13 = 1 by rfl]
  simp

theorem bridge_cont : Continuous bridge := by
  have h := op_cont
  unfold bridge coreOp
  fun_prop

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.gap_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
