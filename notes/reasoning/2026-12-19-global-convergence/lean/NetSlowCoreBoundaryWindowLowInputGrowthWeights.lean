import NetSlowCoreBoundaryWindowLowInputSlowBind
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

theorem growth_weights {A B C H : ℝ} (pa : 0 < A) (pb : 0 < B) (pc : 0 < C) (ph : 0 < H) :
    ∃ x t : ℝ, 0 < x ∧ 0 < t ∧ A*x ≤ 2*(A+B) ∧ H*t ≤ 3*C ∧
      B*(1-x+t)+A*(2-x) ≤ 0 ∧ C*(1+x-t)-H*t < 0 := by
  let a := B/A
  let c := C/H
  have ea : A*a = B := mul_div_cancel₀ _ pa.ne'
  have ec : H*c = C := mul_div_cancel₀ _ ph.ne'
  have ca : 0 < a := div_pos pb pa
  have cc : 0 < c := div_pos pc ph
  rcases le_total a c with l|l
  · by_cases h : 3*c ≤ 3+2*a
    · refine ⟨2+2*a,3*c,by positivity,by positivity,by linarith only [ea],
        by linarith only [ec],?_,?_⟩
      · linarith only [ea,mul_le_mul_of_nonneg_left h pb.le]
      linarith only [ec,mul_le_mul_of_nonneg_left l pc.le,mul_pos pc cc]
    refine ⟨2+2*a,3+2*a,by positivity,by positivity,by linarith only [ea],
      by linarith only [ec,mul_le_mul_of_nonneg_left (le_of_not_ge h) ph.le],by linarith only [ea],?_⟩
    linarith only [ph,mul_pos ph ca]
  have le := mul_le_mul_of_nonneg_left l pa.le
  rcases le_total c 1 with h|h
  · refine ⟨2+2*c,3*c,by positivity,by positivity,by linarith only [ea,le],
      by linarith only [ec],?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left h pb.le,mul_pos pa cc]
    linarith only [ec,mul_pos pc cc]
  refine ⟨2+2*c,1+2*c,by positivity,by positivity,by linarith only [ea,le],
    by linarith only [ec,mul_le_mul_of_nonneg_left h ph.le],?_,?_⟩
  · linarith only [mul_pos pa cc]
  linarith only [ec,ph]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.growth_weights
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
