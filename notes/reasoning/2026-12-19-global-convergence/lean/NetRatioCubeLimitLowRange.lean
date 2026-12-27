import NetRatioCubeLimitLow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube.Limit
open Coupled Coupled.Wide Profile Cube

variable {l d M o r y : ℝ}

theorem flat_region (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hm : m ∈ ({0,1} : Set ℝ)) (ho : o ∈ ({0,80} : Set ℝ)) :
    pass l d m 1 o r y := by
  intro X Y U C H
  have a := check48 l hl d hd m hm o ho
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 800 by norm_num)
  apply (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le)
    (verify (a (0,0) (by simp)) X Y U C H))
    (mul_nonneg hr (verify (a (800,0) (by simp)) X Y U C H)))
    (mul_nonneg hy (verify (a (0,800) (by simp)) X Y U C H))).trans
  apply le_of_eq
  unfold loss5
  ring

set_option maxHeartbeats 1600000 in
theorem flat_bound (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hm : 0 < m) (hu : m ≤ M) (po : 0 < o) (ho : o ≤ 80*M)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) :
    pass l d m M o r y := by
  intro X Y U C H
  have a (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (z : ℝ) (hz : z ∈ ({0,1} : Set ℝ)) :
      0 ≤ loss5 x z m M o r y X Y U C H := by
    have w (u : ℝ) (h : u ∈ ({0,1} : Set ℝ)) (v : ℝ) (hv : v ∈ ({0,80} : Set ℝ)) :=
      flat_region hr hy le hx hz h hv X Y U C H
    apply nonneg_of_mul_nonneg_right _ (show 0 < 80*M by linarith)
    apply (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hu) (add_nonneg
        (mul_nonneg (sub_nonneg.mpr ho) (w 0 (by simp) 0 (by simp)))
        (mul_nonneg po.le (w 0 (by simp) 80 (by simp)))))
      (mul_nonneg hm.le (add_nonneg
        (mul_nonneg (sub_nonneg.mpr ho) (w 1 (by simp) 0 (by simp)))
        (mul_nonneg po.le (w 1 (by simp) 80 (by simp)))))).trans
    apply le_of_eq
    unfold loss5
    ring
  have w (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) :
      0 ≤ loss5 x d m M o r y X Y U C H := by
    apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (a x hx 0 (by simp)))
      (mul_nonneg hd.1 (a x hx 1 (by simp)))).trans
    apply le_of_eq
    unfold loss5
    ring
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (w 0 (by simp)))
    (mul_nonneg hl.1 (w 1 (by simp)))).trans
  apply le_of_eq
  unfold loss5
  ring

#print axioms flat_bound
end RatioCube.Limit
end
end GlobalEnvZ.Crossing.Net
