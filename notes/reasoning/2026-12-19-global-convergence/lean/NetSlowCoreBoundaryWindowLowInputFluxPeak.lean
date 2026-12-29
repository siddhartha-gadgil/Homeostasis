import NetSlowCoreBoundaryWindowLowInputFluxShape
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

theorem flux_split (w : Rest k m E R P T L U S v) (hu : u ∈ S) :
    k 5*(u 3*u 4-v 3*v 4) = -k 5*u 4*(mobile (u-v)+(u-v) 5)
      -k 5*v 3*((u-v) 6+(u-v) 7+(u-v) 5) := by
  have e := congrFun (w.core.totals _ hu) 0
  have f := congrFun (w.core.totals _ w.hv) 0
  have g := congrFun (w.core.totals _ hu) 1
  have h := congrFun (w.core.totals _ w.hv) 1
  simp [envzCons] at e f g h
  simp only [mobile,Pi.sub_apply]
  linear_combination k 5*u 4*(e-f) + k 5*v 3*(g-h)

set_option maxHeartbeats 1400000 in
theorem flux_peak (w : Rest k m E R P T L U S v) (hm : 0 < m)
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (hz : x ∈ S)
    (e : vel k m E R x v 5 = 0) :
    (k 6+k 7+k 5*x 4)*|(x-v) 5| ≤ k 5*x 4*|mobile (x-v)|+k 5*v 3*M := by
  have h : (k 6+k 7+k 5*v 3+m+k 5*x 4)*(x-v) 5 =
      -(k 5*x 4)*mobile (x-v)-(k 5*v 3)*((x-v) 6+(x-v) 7) := by
    have l := flux_split w hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at l ⊢
    linarith only [l,e]
  have g := add_pos (w.pos 6) (w.pos 7)
  have p := mul_pos (w.pos 5) (w.hp.1 3)
  have n := mul_nonneg (w.pos 5).le (w.core.nonneg _ hz 4)
  have pos := add_pos_of_pos_of_nonneg (add_pos (add_pos g p) hm) n
  have t := (congrArg abs h).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos pos,abs_mul,abs_neg,abs_of_nonneg n,abs_mul,abs_of_pos p] at t
  have out : |(x-v) 6+(x-v) 7| ≤ M := by
    have y := bd x hz
    unfold mag5 SlowCore.size at y
    apply (abs_add_le _ _).trans
    linarith only [y,abs_nonneg ((x-v) 0),abs_nonneg ((x-v) 1),abs_nonneg ((x-v) 2)]
  linarith only [t,mul_le_mul_of_nonneg_left out p.le,
    mul_nonneg (add_pos p hm).le (abs_nonneg ((x-v) 5))]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.flux_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
