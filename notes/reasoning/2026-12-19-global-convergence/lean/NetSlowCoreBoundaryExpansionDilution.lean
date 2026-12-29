import NetSlowCoreBoundaryExpansionBarrier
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

theorem moving (m E R : ℝ) (hm : 0 ≤ m) : velocity rates m E R state ≠ 0 := by
  intro h
  have a := congrFun h 2
  norm_num [velocity,envz_field,rates,state] at a
  linarith

theorem damp (m E R : ℝ) :
    both (fderiv ℝ (velocity rates m E R) state) (f,v) =
      both J (f,v) - m • ((f,v) : Pair) := by
  have a (w : Species) : fderiv ℝ (velocity rates m E R) state w = J w - m • w := by
    rw [← jacobian E R,Binding.jac,Binding.jac,zero_smul,sub_zero]
    abel
  exact Prod.ext (a f) (a v)

theorem expansion {F : Pair → ℝ} (h : Weight F) (pos : 0 < F (f,v))
    (m E R : ℝ) (hm : m < 301/300) :
    0 < fderiv ℝ F (f,v) (both (fderiv ℝ (velocity rates m E R) state) (f,v)) := by
  rw [damp,map_sub,map_smul,smul_eq_mul,expands h,euler h]
  linarith only [mul_lt_mul_of_pos_right hm pos]

end Expansion
end Rim
#print axioms Rim.Expansion.expansion
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
