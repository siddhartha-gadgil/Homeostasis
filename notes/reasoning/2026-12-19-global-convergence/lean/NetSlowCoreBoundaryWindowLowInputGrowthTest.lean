import NetSlowCoreBoundaryWindowLowInputGrowthGain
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

theorem growth_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (pos : 0 < spareExit k m)
    (test : 2*feed k m*(k 0+m+k 1)*(k 9+k 10+m) < (m-3*feed k m)*spareExit k m) :
    Cut.ClassGlobal k m E R := by
  have hy : m = 0 → Growth.Y k < R := by intro e; exact (hm.ne' e).elim
  obtain ⟨v,hp,tv⟩ := steady hk hm.le he hr hy
  have a := add_pos (hk 0) hm
  have j := add_pos (add_pos (hk 3) (hk 4)) hm
  obtain ⟨X,T,px,pt,bx,bt,x,t⟩ := growth_weights a (hk 1) (hk 2) j
  have f : k 4*T ≤ 3*feed k m := by
    apply le_of_mul_le_mul_right _ j
    have e : feed k m*(k 3+k 4+m) = k 2*k 4 := div_mul_cancel₀ _ j.ne'
    linarith only [e,mul_le_mul_of_nonneg_left bt (hk 4).le]
  have y := mul_pos (hk 8) (hp.1 6)
  have g : k 8*v 6*X < m-3*feed k m := by
    apply lt_of_mul_lt_mul_left _ (mul_pos pos a).le
    linarith only [mul_le_mul_of_nonneg_right bx (mul_pos pos y).le,
      mul_le_mul_of_nonneg_right (growth_gain hk hm hp) (add_pos a (hk 1)).le,
      mul_lt_mul_of_pos_right test a]
  have l : k 4*T < m := by linarith only [f,g,mul_pos y px]
  let w : Six := ![1,1,1,1,X,T]
  have pw (i) : 0 < w i := by fin_cases i <;> simp [w,px,pt]
  apply Window.global hk he hr hm.le hy tv (funext hp.2) pw
  intro S c _ u hu i
  have n := c.nonneg u hu
  refine ⟨k 5*v 4,k 5*u 3,k 8*u 0,k 8*v 6,mul_nonneg (hk 5).le (n 3),
    mul_nonneg (hk 8).le (n 0),y.le,?_,?_⟩
  · constructor <;> ring
  fin_cases i <;> simp [cost,w] <;>
    linarith only [l,x,t,g,f,mul_pos (hk 5) (hp.1 4),hm]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.growth_test
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
