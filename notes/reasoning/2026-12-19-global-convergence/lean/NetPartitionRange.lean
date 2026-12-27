import NetPartition
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

variable {t l d M o r y : ℝ}

theorem flat_region (hp : 0 < amount p) (ok : tests p 0) (ht : t ∈ ({0,1} : Set ℝ)) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hm : m ∈ ({0,1} : Set ℝ)) (ho : o ∈ ({0,80} : Set ℝ)) :
    pass p t l d m 1 o r y := by
  intro X Y U C H
  have a := ok t ht l hl d hd m hm o ho
  apply nonneg_of_mul_nonneg_right _ hp
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le)
    (verify (a (0,0) (by simp)) X Y U C H))
    (mul_nonneg hr (verify (a (1,0) (by simp)) X Y U C H)))
    (mul_nonneg hy (verify (a (0,1) (by simp)) X Y U C H))).trans
  apply le_of_eq
  simp [loss5,J,F]
  ring

set_option maxHeartbeats 3500000 in
theorem flat_bound (hp : 0 < amount p) (ok : tests p 0) (ht : t ∈ ({0,1} : Set ℝ)) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (hm : 0 < m) (hu : m ≤ M) (po : 0 < o) (ho : o ≤ 80*M)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) :
    pass p t l d m M o r y := by
  intro X Y U C H
  have a (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (z : ℝ) (hz : z ∈ ({0,1} : Set ℝ)) :
      0 ≤ loss5 p t x z m M o r y X Y U C H := by
    have w (u : ℝ) (h : u ∈ ({0,1} : Set ℝ)) (v : ℝ) (hv : v ∈ ({0,80} : Set ℝ)) :=
      flat_region hp ok ht hr hy le hx hz h hv X Y U C H
    apply nonneg_of_mul_nonneg_right _ (show 0 < 80*M by linarith)
    apply (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hu) (add_nonneg
        (mul_nonneg (sub_nonneg.mpr ho) (w 0 (by simp) 0 (by simp)))
        (mul_nonneg po.le (w 0 (by simp) 80 (by simp)))))
      (mul_nonneg hm.le (add_nonneg
        (mul_nonneg (sub_nonneg.mpr ho) (w 1 (by simp) 0 (by simp)))
        (mul_nonneg po.le (w 1 (by simp) 80 (by simp)))))).trans
    apply le_of_eq
    simp [loss5,J,F]
    ring
  have w (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) :
      0 ≤ loss5 p t x d m M o r y X Y U C H := by
    apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (a x hx 0 (by simp)))
      (mul_nonneg hd.1 (a x hx 1 (by simp)))).trans
    apply le_of_eq
    simp [loss5,J,F]
    ring
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (w 0 (by simp)))
    (mul_nonneg hl.1 (w 1 (by simp)))).trans
  apply le_of_eq
  simp [loss5,J,F]
  ring

#print axioms flat_bound

end Partition
end
end GlobalEnvZ.Crossing.Net
