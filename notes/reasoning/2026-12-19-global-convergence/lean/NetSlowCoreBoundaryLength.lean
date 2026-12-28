import NetSlowCoreBoundaryPreserve
import VariationAreaSupport
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def size (v : Species) : ℝ := ∑ i, v i ^ 2

theorem size_pos {v : Species} (h : v ≠ 0) : 0 < size v := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro e
  apply h
  funext j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (v i))).mp e.symm j (Finset.mem_univ _))

theorem size_lower {v : Species} (h : 1 ≤ ‖v‖) : 1 ≤ size v := by
  by_contra! lt
  apply h.not_gt
  rw [pi_norm_lt_iff zero_lt_one]
  intro i
  have l : v i ^ 2 ≤ size v :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,abs_lt]
  constructor <;> nlinarith

theorem size_rate {w : ℝ → Species} {v : Species} {t : ℝ} (h : HasDerivAt w v t) :
    HasDerivAt (fun s => size (w s)) (2 * ∑ i, w t i * v i) t := by
  rw [Finset.mul_sum]
  unfold size
  apply HasDerivAt.fun_sum
  intro i _
  simpa [mul_assoc] using! ((hasDerivAt_pi.mp h) i).pow 2

end Rim
#print axioms Rim.size_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
