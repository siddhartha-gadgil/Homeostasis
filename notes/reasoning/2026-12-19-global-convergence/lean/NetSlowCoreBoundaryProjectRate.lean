import NetSlowCoreBoundaryRayleigh
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem project_rate {F w : ℝ → Species} {t : ℝ} {J : Species →L[ℝ] Species}
    (hf : F t ≠ 0) (df : HasDerivAt F (J (F t)) t) (dw : HasDerivAt w (J (w t)) t) :
    ∃ c : ℝ, HasDerivAt (fun s => strip (F s) (w s))
      (J (strip (F t) (w t)) - c • F t) t := by
  let b := fun s => coeff (F s) (w s)
  have d : DifferentiableAt ℝ b t := by
    have a := df.differentiableAt
    have h := dw.differentiableAt
    have n : DifferentiableAt ℝ (fun s => ∑ i, F s i * w s i) t := by fun_prop
    exact n.div (size_rate df).differentiableAt (size_pos hf).ne'
  refine ⟨deriv b t,?_⟩
  have y := dw.sub (d.hasDerivAt.smul df)
  convert y using 1 <;> try rfl
  simp only [strip,map_sub,map_smul,b]
  abel

theorem log_rate {F w : ℝ → Species} {t : ℝ} {J : Species →L[ℝ] Species}
    (hf : F t ≠ 0) (df : HasDerivAt F (J (F t)) t) (dw : HasDerivAt w (J (w t)) t)
    (nz : strip (F t) (w t) ≠ 0) :
    HasDerivAt (fun s => Real.log (size (strip (F s) (w s))) / 2)
      (rate J (strip (F t) (w t))) t := by
  obtain ⟨c,d⟩ := project_rate hf df dw
  let v := strip (F t) (w t)
  have eq : ∑ i, v i * (J v - c • F t) i = ∑ i, v i * J v i := by
    calc
      _ = (∑ i, v i * J v i) - c * ∑ i, F t i * v i := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [show ∑ i, F t i * v i = 0 from orthogonal hf _,mul_zero,sub_zero]
  have y := ((size_rate d).log (size_pos nz).ne').div_const 2
  convert y using 1
  change rate J v = (2 * ∑ i, v i * (J v - c • F t) i) / size v / 2
  rw [eq,rate]
  ring

end Rim
#print axioms Rim.log_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
