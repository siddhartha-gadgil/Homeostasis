import NetSlowCoreBoundaryWindowLowInputWeightedClock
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


theorem WeightedClock.times (w : WeightedClock k E R P T H)
    (hm : 0 < m) (mild : m ≤ 8*SlowCore.speed k E R) :
    100*m*T*H ≤ 1 ∧ 100*m*T ≤ 1 ∧ 10*m ≤ k 0 := by
  have p := one_pos.trans_le w.unit
  have t := mul_pos hm w.pt
  have l : 100*m*T*H ≤ 1 := by
    linarith only [w.slow,mul_le_mul_of_nonneg_right mild (mul_pos w.pt p).le,mul_pos t p]
  have h : 100*m*T ≤ 1 := by linarith only [l,mul_le_mul_of_nonneg_left w.unit t.le]
  have a : delayA k ≤ H*T := by
    rw [← w.toClock.exchange.2]
    exact mul_le_mul w.ratio w.bounds.1 w.pp.le p.le
  refine ⟨l,h,?_⟩
  have j : 10*m*(1/k 0) ≤ 1 := by
    change 10*m*delayA k ≤ 1
    linarith only [l,mul_le_mul_of_nonneg_left a hm.le,mul_pos t p]
  rwa [← mul_div_assoc,mul_one,div_le_one (w.pos 0)] at j

theorem weighted_small (w : WeightedClock k E R P T H) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hp : Growth.PositiveSteady k m E R v) (tv : envzCons v = ![E,R]) :
    2*H*mobile v ≤ E := by
  obtain ⟨l,h,e⟩ := w.times hm mild
  have f := flux_stationary w.pos hm.le w.he
    (show v ∈ pool E R from ⟨fun i => (hp.1 i).le,tv⟩) (hp.2 5)
  have g := (rest_gain w.toClock hp w.he hm.le h e).1
  have p := one_pos.trans_le w.unit
  linarith only [mul_le_mul_of_nonneg_left g p.le,mul_le_mul_of_nonneg_left f (mul_pos w.pt p).le,
    mul_le_mul_of_nonneg_right w.slow w.he.le,mul_le_mul_of_nonneg_right l w.he.le,w.he]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_small
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
