import NetSlowCoreBoundaryWindowLowInputBridge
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

theorem bridge_split (w : Bridge k m E R M a b S v) (hu : u ∈ S) :
    k 5*(u 3*u 4-v 3*v 4) = -k 5*u 4*(mobile (u-v)+(u-v) 5)
      -k 5*v 3*((u-v) 6+(u-v) 7+(u-v) 5) := by
  have e := congrFun (w.core.totals _ hu) 0
  have f := congrFun w.tv 0
  have g := congrFun (w.core.totals _ hu) 1
  have h := congrFun w.tv 1
  simp [envzCons] at e f g h
  simp only [mobile,Pi.sub_apply]
  linear_combination k 5*u 4*(e-f) + k 5*v 3*(g-h)

set_option maxHeartbeats 1400000 in
theorem bridge_cost (w : Bridge k m E R M a b S v) (hu : u ∈ S) :
    |b*(u 5-v 5)| ≤ M/4 := by
  obtain ⟨z,hz,lim,e⟩ := row_single w.core (funext w.hp.2) hu 5
  have h : (k 6+k 7+k 5*v 3+m+k 5*z 4)*(z-v) 5 =
      -(k 5*z 4)*mobile (z-v)-(k 5*v 3)*((z-v) 6+(z-v) 7) := by
    have l := bridge_split w hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at l ⊢
    linarith only [l,e]
  have g := add_pos (w.hk 6) (w.hk 7)
  have p := mul_pos (w.hk 5) (w.hp.1 3)
  have n := mul_nonneg (w.hk 5).le (w.core.nonneg _ hz 4)
  have pos := add_pos_of_pos_of_nonneg (add_pos (add_pos g p) w.hm) n
  have t := (congrArg abs h).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos pos,abs_mul,abs_neg,abs_of_nonneg n,abs_mul,abs_of_pos p] at t
  have out : |(z-v) 6+(z-v) 7| ≤ M := by
    have y := w.bd z hz
    unfold mag5 SlowCore.size at y
    apply (abs_add_le _ _).trans
    linarith only [y,abs_nonneg ((z-v) 0),abs_nonneg ((z-v) 1),abs_nonneg ((z-v) 2)]
  have x : |mobile (z-v)| ≤ M/40 := w.sensor z hz 3 (by decide)
  have q : 4*b*(k 5*v 3) ≤ k 6+k 7+k 5*v 3 := by
    apply le_of_mul_le_mul_left _ (add_pos g p)
    linarith only [sq_nonneg (k 6+k 7-k 5*v 3),mul_pos (w.hk 6) p,
      mul_nonneg w.wa.1 (mul_pos (w.hk 7) p).le,congrArg (fun r => r*(k 5*v 3)) w.cancel]
  rw [abs_mul,abs_of_nonneg w.wb.1]
  apply (mul_le_mul_of_nonneg_left lim w.wb.1).trans
  apply le_of_mul_le_mul_left _ pos
  have bn := w.wb.1
  linarith only [mul_le_mul_of_nonneg_left t bn,
    mul_le_mul_of_nonneg_left x (mul_nonneg bn n),
    mul_le_mul_of_nonneg_left out (mul_nonneg bn p.le),
    mul_le_mul_of_nonneg_right q w.pos.le,mul_pos w.hm w.pos,
    mul_le_mul_of_nonneg_right w.wb.2 (mul_nonneg n w.pos.le),mul_nonneg n w.pos.le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_cost
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
