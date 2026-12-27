import NetCoupledAround
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

set_option maxRecDepth 6000

def ok (p : Species) (l m o D I N r y : ℝ) := ∀ v, 0 ≤ cost p l m o D I N r y v

variable {l o D I N r y : ℝ}

set_option maxHeartbeats 5500000 in
theorem region (pr : 0 < amount p) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (a : tested l m o D I N 0 0 p) (b : tested l m o D I N 1 0 p) (c : tested l m o D I N 0 1 p) :
    ok p l m o D I N r y := by
  intro v
  apply nonneg_of_mul_nonneg_right _ pr
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a v))
    (mul_nonneg hr (b v))) (mul_nonneg hy (c v))).trans
  apply le_of_eq
  unfold cost
  generalize tune p l = q
  simp [bill,work,flow]
  ring

set_option maxHeartbeats 5500000 in
theorem ray (ho : 80*m ≤ o)
    (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (cap : D+I+N ≤ 12*m)
    (a : ok p l 1 80 0 0 0 r y) (b : ok p l 1 80 12 0 0 r y)
    (c : ok p l 1 80 0 12 0 r y) (d : ok p l 1 80 0 0 12 r y)
    (e : ok p l 0 1 0 0 0 r y) : ok p l m o D I N r y := by
  intro v
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 12 by norm_num)
  apply (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr cap) (a v))
    (mul_nonneg hd.le (b v))) (mul_nonneg hi.le (c v)))
    (mul_nonneg hn.le (d v)))
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 12 by norm_num) (sub_nonneg.mpr ho))
      (e v))).trans
  apply le_of_eq
  unfold cost
  generalize tune p l = q
  simp [bill,work,flow]
  ring


end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
