import NetSlowCoreBoundaryTransverse
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def scale (v : Species) := Real.exp (-(Real.log (size v) / 2))
def direction (v : Species) := scale v • v
def sigma (J : Species →L[ℝ] Species) (v : Species) := ∑ i, v i * J v i
def tilt (F : Species) (J : Species →L[ℝ] Species) (v : Species) :=
  ∑ i, (J F i * v i + F i * J v i)
def angular (F : Species) (J : Species →L[ℝ] Species) (v : Species) :=
  J v - sigma J v • v - (tilt F J v / size F) • F

theorem size_direction {v : Species} (hv : v ≠ 0) : size (direction v) = 1 := by
  simp only [size,direction,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  change scale v ^ 2 * size v = 1
  rw [scale,sq,← Real.exp_add,show -(Real.log (size v) / 2) + -(Real.log (size v) / 2) =
    -Real.log (size v) by ring,Real.exp_neg,Real.exp_log (size_pos hv),
    inv_mul_cancel₀ (size_pos hv).ne']

theorem sigma_direction (J : Species →L[ℝ] Species) {v : Species} (hv : v ≠ 0) :
    sigma J (direction v) = rate J v := by
  have a := scaled_rate J v (Real.exp_pos (-(Real.log (size v) / 2))).ne'
  change rate J (direction v) = rate J v at a
  unfold rate at a
  rw [size_direction hv,div_one] at a
  exact a

end Rim
#print axioms Rim.sigma_direction
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
