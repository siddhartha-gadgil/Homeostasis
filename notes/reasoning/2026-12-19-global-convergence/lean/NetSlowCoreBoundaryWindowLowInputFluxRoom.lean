import NetSlowCoreBoundaryWindowLowInputFluxCross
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

open AllCapture
variable {ε U c T P : ℝ}

def roomTest (k : Nine.Rates) (E R T : ℝ) :=
  820*T*k 7*k 5*R ≤ k 6+k 7+k 5*max 0 (R-Growth.Y k-4*E)

theorem flux_room (w : Rest k m E R P T L U S v) (he : 0 < E) (hm : 0 < m)
    (fac : Cut.factor k ≤ 3) (test : roomTest k E R T)
    (hz : u ∈ S) : 820*T*k 7*k 5*R ≤ k 6+k 7+k 5*u 4 := by
  have g := SlowCore.active w.pos he hm.le w.core (by intro e; exact (hm.ne' e).elim) u hz
  have n := w.core.nonneg _ hz
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (w.core.totals _ hz) 0
  have tr : u 4+u 5+u 6+u 7 = R := congrFun (w.core.totals _ hz) 1
  have l : max 0 (R-Growth.Y k-4*E) ≤ u 4 := by
    apply max_le (n 4)
    have a : 0 ≤ mobile u := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
    have h := mul_le_mul_of_nonneg_right fac a
    unfold mobile at g h
    linarith only [g,h,te,tr,n 0,n 1,n 2,n 3,n 5]
  unfold roomTest at test
  linarith only [test,mul_le_mul_of_nonneg_left l (w.pos 5).le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.flux_room
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
