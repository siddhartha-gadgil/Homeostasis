import NetSlowCoreBoundaryCarry
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem rescale {F : Species} (hf : F ≠ 0) (w : Species) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Transverse.unit F (a • (w - b • F)) = Transverse.unit F w := by
  have e : Transverse.coeff F (a • (w - b • F)) = a * (Transverse.coeff F w - b) := by
    have eq : ∑ i, F i * (a • (w - b • F)) i =
        a * ((∑ i, F i * w i) - b * ∑ i, F i ^ 2) := by
      rw [Finset.mul_sum _ _ b,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring
    unfold Transverse.coeff
    have nn : (∑ i, F i ^ 2) ≠ 0 := (size_pos hf).ne'
    rw [eq,mul_div_assoc,sub_div,mul_div_cancel_right₀ _ nn]
  have j : strip F (a • (w - b • F)) = a • strip F w := by
    unfold strip
    rw [e]
    module
  unfold Transverse.unit
  rw [j,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]

end Rim
#print axioms Rim.rescale
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
