import NetSlowCoreBoundaryWindowLowInputGrowthWeights
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

def spareExit (k : Nine.Rates) (m : ℝ) := k 1*(k 10+m)-m*feed k m

theorem growth_gain (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v) :
    spareExit k m*(k 8*v 6) ≤ feed k m*(k 0+m)*(k 9+k 10+m) := by
  have n := hp.1
  have a := hp.2 0
  have t := hp.2 2
  have p := hp.2 3
  have c := hp.2 5
  have y := hp.2 6
  have h := hp.2 7
  simp [envz_field] at a t p c y h
  have eq : (k 3+k 4+m)*v 2 = k 2*v 1 := by linarith only [t]
  have f : feed k m*v 1 = k 4*v 2 := by
    unfold feed
    rw [div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (hk 3) (hk 4)) hm).ne']
    linarith only [congrArg (fun x => k 4*x) eq]
  have out : (k 10+m)*v 7 ≤ feed k m*v 1 := by
    linarith only [p,c,y,h,f,mul_pos hm (n 3),mul_pos hm (n 5),mul_pos hm (n 6)]
  have z : k 1*v 1 = (k 0+m)*v 0+m*v 7 := by linarith only [a,h]
  have b : spareExit k m*v 7 ≤ feed k m*(k 0+m)*v 0 := by
    unfold spareExit
    linarith only [mul_le_mul_of_nonneg_left out (hk 1).le,congrArg (fun x => feed k m*x) z]
  apply le_of_mul_le_mul_right _ (n 0)
  linarith only [mul_le_mul_of_nonneg_left b (add_pos (add_pos (hk 9) (hk 10)) hm).le,
    congrArg (fun x => spareExit k m*x) h]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.growth_gain
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
