import NetSlowCoreBoundaryEuclidean
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {F w : ℝ → Species} {t : ℝ} {J : Species →L[ℝ] Species}

theorem tilt_eq {c : ℝ} (hf : F t ≠ 0) (df : HasDerivAt F (J (F t)) t)
    (dw : HasDerivAt w (J (w t) - sigma J (w t) • w t - c • F t) t)
    (orth : ∀ s, ∑ i, F s i * w s i = 0) :
    c = tilt (F t) J (w t) / size (F t) := by
  let v := J (w t) - sigma J (w t) • w t - c • F t
  have d : HasDerivAt (fun s => ∑ i, F s i * w s i)
      (∑ i, (J (F t) i * w t i + F t i * v i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact ((hasDerivAt_pi.mp df) i).mul ((hasDerivAt_pi.mp dw) i)
  rw [show (fun s => ∑ i, F s i * w s i) = fun _ => 0 from funext orth] at d
  have e := d.unique (hasDerivAt_const t 0)
  have l : tilt (F t) J (w t) - sigma J (w t) * (∑ i, F t i * w t i) - c * size (F t) = 0 := by
    rw [← e,tilt,size,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [orth,mul_zero,sub_zero] at l
  exact (eq_div_iff (size_pos hf).ne').mpr (sub_eq_zero.mp l).symm

end Rim
#print axioms Rim.tilt_eq
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
