import NetSlowCoreBoundaryWindowLowInputRangeGap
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


set_option maxHeartbeats 2800000 in
theorem range_large (w : Excursion k m E R P T L S v) (ph : 1 ≤ H)
    (bf : 1/k 10 ≤ P) (dk : d*(k 9+k 10+m) = k 8) (dp : 0 < d)
    (margin : H*(d*v 6)+1 ≤ H) (big : 8*H*(P*L) ≤ v 0)
    (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    |six (u-v) i| ≤ 20*H*T*L := by
  obtain ⟨x,hx,xl,xh,xe⟩ := range_output w (c:=1) (.inl rfl)
  obtain ⟨y,hy,yl,yh,ye⟩ := range_output w (c:=-1) (.inr rfl)
  obtain ⟨z,hz,e,_,r,g⟩ := excursion_span w (c:=1) (.inl rfl)
  obtain ⟨p,hp,t,_,s,j⟩ := excursion_span w (c:=-1) (.inr rfl)
  have B := add_pos_of_pos_of_nonneg (add_pos (w.pos 9) (w.pos 10)) w.hm
  have nz := w.core.nonneg _ hz
  have np := w.core.nonneg _ hp
  have nx := w.core.nonneg _ hx
  have ny := w.core.nonneg _ hy
  have pl := mul_nonneg w.pp.le w.ln
  have le : v 6 ≤ y 6 := by linarith only [yl v w.hv]
  have pos : z 7-v 7 ≤ (v 0+P*L)*(d*y 6)-v 0*(d*v 6) := by
    have a : z 0*z 6 ≤ (v 0+P*L)*y 6 := mul_le_mul (by linarith only [r z hz])
      (by linarith only [yl z hz]) (nz 6) (add_nonneg (w.hp.1 0).le pl)
    apply le_of_mul_le_mul_left _ B
    linarith only [e,mul_le_mul_of_nonneg_left a (w.pos 8).le,
      congrArg (fun q => ((v 0+P*L)*y 6-v 0*v 6)*q) dk]
  have neg : v 7-p 7 ≤ v 0*(d*v 6)-(v 0-P*L)*(d*x 6) := by
    have a : (v 0-P*L)*x 6 ≤ p 0*p 6 := mul_le_mul (by linarith only [s p hp])
      (by linarith only [xl p hp]) (nx 6) (np 0)
    apply le_of_mul_le_mul_left _ B
    linarith only [t,mul_le_mul_of_nonneg_left a (w.pos 8).le,
      congrArg (fun q => ((v 0-P*L)*x 6-v 0*v 6)*q) dk]
  have low : v 0*(d*v 6) ≤ (v 0+(z 7-v 7)+P*L+(1/k 10)*L)*(d*x 6)+(1/k 10)*L := by
    have a : x 0 ≤ v 0+(z 7-v 7)+P*L+(1/k 10)*L := by linarith only [r x hx,xh]
    apply le_of_mul_le_mul_left _ B
    linarith only [xe,mul_le_mul_of_nonneg_right a (mul_nonneg (w.pos 8).le (nx 6)),
      congrArg (fun q => ((v 0+(z 7-v 7)+P*L+(1/k 10)*L)*x 6-v 0*v 6)*q) dk]
  have high : (v 0-(v 7-p 7)-P*L-(1/k 10)*L)*(d*y 6) ≤ v 0*(d*v 6)+(1/k 10)*L := by
    have a : v 0-(v 7-p 7)-P*L-(1/k 10)*L ≤ y 0 := by linarith only [s y hy,yh]
    apply le_of_mul_le_mul_left _ B
    linarith only [ye,mul_le_mul_of_nonneg_right a (mul_nonneg (w.pos 8).le (ny 6)),
      congrArg (fun q => ((v 0-(v 7-p 7)-P*L-(1/k 10)*L)*y 6-v 0*v 6)*q) dk]
  have b := range_gap ph pl (mul_le_mul_of_nonneg_right bf w.ln) (mul_nonneg dp.le (nx 6))
    (mul_le_mul_of_nonneg_left (show x 6 ≤ v 6 by linarith only [xl v w.hv]) dp.le)
    (mul_le_mul_of_nonneg_left le dp.le) margin big pos neg low high
  rw [abs_le]
  constructor <;> linarith only [b,g u hu i hi,j u hu i hi,
    mul_le_mul_of_nonneg_right w.toResidence.le (mul_nonneg (zero_le_one.trans ph) w.ln),
    mul_le_mul_of_nonneg_right ph (mul_nonneg w.pt.le w.ln)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_large
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
