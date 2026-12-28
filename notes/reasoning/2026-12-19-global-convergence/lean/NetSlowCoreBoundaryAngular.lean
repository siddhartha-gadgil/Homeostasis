import NetSlowCoreBoundaryTilt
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

def spin (F w : ℝ → Species) (s : ℝ) := direction (strip (F s) (w s))

theorem spin_orth (hf : F t ≠ 0) : ∑ i, F t i * spin F w t i = 0 := by
  simp only [spin,direction,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (F t _) (scale _)]
  rw [← Finset.mul_sum,orthogonal hf _,mul_zero]

theorem spin_rate (hf : ∀ s, F s ≠ 0) (df : HasDerivAt F (J (F t)) t)
    (dw : HasDerivAt w (J (w t)) t) (nz : strip (F t) (w t) ≠ 0) :
    HasDerivAt (spin F w) (angular (F t) J (spin F w t)) t := by
  obtain ⟨c,d⟩ := project_rate (hf t) df dw
  have a := (log_rate (hf t) df dw nz).neg.exp
  let b := scale (strip (F t) (w t)) * c
  have j : HasDerivAt (spin F w)
      (J (spin F w t) - sigma J (spin F w t) • spin F w t - b • F t) t := by
    convert a.smul d using 1 <;> try rfl
    simp only [spin,sigma_direction J nz]
    simp only [direction,map_smul,b,scale,Pi.neg_apply]
    module
  rw [angular,← tilt_eq (hf t) df j (fun s => spin_orth (hf s))]
  exact j

end Rim
#print axioms Rim.spin_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
