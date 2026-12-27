import NetProfile
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

variable {b : Weights} {e j f l d r y o : ℝ}

theorem pool_interp (hr : 0 < R) (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ R)
    (a : valid p b e j f l d 0 0) (u : valid p b e j f l d R 0)
    (v : valid p b e j f l d 0 R) : valid p b e j f l d r y := by
  intro X Y U C H
  apply nonneg_of_mul_nonneg_right _ hr
  have s := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a X Y U C H))
    (mul_nonneg nr (u X Y U C H))) (mul_nonneg ny (v X Y U C H))
  apply s.trans
  apply le_of_eq
  unfold form
  ring

theorem box (hr : 0 < R) (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ R)
    (h : test p R e b) (ho : o ∈ ({0,2*e} : Set ℝ)) (hl : l ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) 1) :
    valid p b e (delivery p o) (supply p o) l d r y := by
  have row (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) (q : ℝ) (hq : q ∈ ({0,1} : Set ℝ)) :
      valid p b e (delivery p o) (supply p o) a q r y :=
    pool_interp hr nr ny le (verified (h o ho a ha q hq (0,0) (by simp)))
      (verified (h o ho a ha q hq (R,0) (by simp)))
      (verified (h o ho a ha q hq (0,R) (by simp)))
  have line (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) :
      valid p b e (delivery p o) (supply p o) a d r y := by
    intro X Y U C H
    apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (row a ha 0 (by simp) X Y U C H))
      (mul_nonneg hd.1 (row a ha 1 (by simp) X Y U C H))).trans
    apply le_of_eq
    unfold form
    ring
  intro X Y U C H
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (line 0 (by simp) X Y U C H))
    (mul_nonneg hl.1 (line 1 (by simp) X Y U C H))).trans
  apply le_of_eq
  unfold form
  ring

set_option maxHeartbeats 600000 in
theorem interpolate (hr : 0 < R) (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ R)
    (h : test p R e b) (po : 0 < o) (ho : o ≤ 2*e) (hl : l ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) 1) :
    valid p b e (delivery p o) (supply p o) l d r y := by
  intro X Y U C H
  apply nonneg_of_mul_nonneg_right _ (po.trans_le ho)
  have a := box hr nr ny le h (o := 0) (by simp) hl hd X Y U C H
  have u := box hr nr ny le h (o := 2*e) (by simp) hl hd X Y U C H
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ho) a) (mul_nonneg po.le u)).trans
  apply le_of_eq
  unfold form supply delivery
  ring

#print axioms interpolate
end Profile
end
end GlobalEnvZ.Crossing.Net
