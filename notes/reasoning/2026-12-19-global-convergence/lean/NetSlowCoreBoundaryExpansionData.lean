import NetSlowCoreBoundaryRepairGlobal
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
namespace Expansion
open Binding

def rates : Nine.Rates := ![1,20,1,1,1,1,1,20,1,1,20]
def r : ℝ := 84702589209855353/32732918520103050
def l : ℝ := 20344813830336567/1091097284003435
def state : Species := ![1,1,1,l,r,1,20,1]
def f : Species := ![14284,5616,936,-37320,13571,6259,-30055,10225]
def v : Species := ![-6669463950000,1024734153000,153710122950000,-134729164676401,
  12195992823599,-6378193926599,1140235653000,-6958034550000]
def J (w : Species) := Binding.linear rates w + (r*w 3+l*w 4) • (C-Binding.U) +
    (20*w 0+w 6) • (H-A)

theorem positive : (∀ i, 0 < rates i) ∧ (∀ i, 0 < state i) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [rates,state,r,l]

theorem jacobian (E R : ℝ) (w : Species) :
    fderiv ℝ (velocity rates 0 E R) state w = J w := by
  rw [Binding.jac,zero_smul,sub_zero]
  simp [J,rates,state]

theorem free : freePair (f,v) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · ext i; fin_cases i <;> norm_num [envzCons,f]
  · intro h
    norm_num [f] at h
  · ext i; fin_cases i <;> norm_num [envzCons,v]
  · intro t h
    have a := congrFun h 1
    have b := congrFun h 2
    norm_num [f,v] at a b
    linarith

set_option maxHeartbeats 3200000 in
theorem eigen : J f = (4:ℝ) • f ∧ J v = (-299/150:ℝ) • v := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [J,Binding.linear,rates,r,l,f,v,Binding.A,Binding.Z,Binding.T,Binding.H,Binding.C,Binding.U]

end Expansion
end Rim
#print axioms Rim.Expansion.eigen
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
