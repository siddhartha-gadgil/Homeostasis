import NetSlowCoreBoundaryExpansionData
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

variable {F : Pair → ℝ}
theorem second (h : Weight F) :
    fderiv ℝ F (f,v) (0,v) = 2*F (f,v) := by
  have d := directional h (f,v) (0,v)
  have e : (fun t : ℝ => F ((f,v) + t • ((0,v) : Pair))) = fun t => (1+t)^2 * F (f,v) := by
    ext t
    rw [← h.scale,add_smul,one_smul]
    simp
  rw [e] at d
  simpa using d.unique ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul_const (F (f,v)))

theorem expands (h : Weight F) :
    fderiv ℝ F (f,v) (both J (f,v)) = 301/75 * F (f,v) := by
  have e : both J (f,v) = (4:ℝ) • ((f,v) : Pair) - (899/150:ℝ) • ((0,v) : Pair) := by
    change (J f,J v) = _
    rw [eigen.1,eigen.2]
    ext i <;> simp [smul_eq_mul]
    ring
  rw [e,map_sub,map_smul,map_smul,euler h,second h,smul_eq_mul,smul_eq_mul]
  ring

theorem split_J : both J (f,v) = both (Binding.linear rates) (f,v) +
    r • impulse 3 (C-Binding.U) (f,v) + l • impulse 4 (C-Binding.U) (f,v) +
    (20:ℝ) • impulse 0 (H-A) (f,v) + impulse 6 (H-A) (f,v) := by
  ext i <;> simp only [both,J,impulse,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end Expansion
end Rim
#print axioms Rim.Expansion.expands
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
