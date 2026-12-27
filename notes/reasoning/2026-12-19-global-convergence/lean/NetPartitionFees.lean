import NetPartitionRange
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def cc (p : Species) (m M o : ℝ) := ((p 4+p 5)/p 5)*J p M o/(J p M o+m)
def ch (p : Species) (m M o : ℝ) := 40*((p 6+p 7)/p 7)*M/(o+m)
def weighted (p : Species) (m M o : ℝ) (w u : Vec) :=
  24000*M/o*w 0*u 0+88*w 1*u 1+39*w 2*u 2+cc p m M o*w 3*u 3+
  ch p m M o*w 4*u 4+w 5*u 5

set_option maxHeartbeats 3000000 in
theorem low_fees {t l d M o r y : ℝ} (hp : ∀ j, 0 < p j) (ok : tests p 0)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (hm : 0 < m) (hu : m ≤ M) (po : 0 < o) (ho : o ≤ 80*M)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (v : Vec) :
    weighted p m M o v (motion p t l d m M o r y v) + M/2*(v 5)^2 ≤ 0 := by
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have pr : 0 < amount p := by unfold amount; positivity
  have a : pass p t l d m M o r y := by
    intro X Y U C H
    have e (u : ℝ) (h : u ∈ ({0,1} : Set ℝ)) :=
      flat_bound pr ok h hr hy le hm hu po ho hl hd X Y U C H
    apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (e 0 (by simp)))
      (mul_nonneg ht.1 (e 1 (by simp)))).trans
    apply le_of_eq
    unfold loss5
    ring
  specialize a (v 0) (v 1) (v 2) (v 3) (v 4)
  have pm := hm.trans_le hu
  have b : (40*M-o)*v 4*v 5 ≤ M/2*((v 5)^2+1600*(v 4)^2) := by
    rcases le_total 0 (v 4*v 5) with h|h
    · linarith only [mul_nonneg pm.le (sq_nonneg (v 5-40*v 4)),mul_nonneg po.le h]
    linarith only [mul_nonneg pm.le (sq_nonneg (v 5+40*v 4)),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ho) h]
  apply le_trans _ (neg_nonpos.mpr a)
  apply le_trans _ (show -loss5 p t l d m M o r y (v 0) (v 1) (v 2) (v 3) (v 4) +
      ((40*M-o)*v 4*v 5-M/2*((v 5)^2+1600*(v 4)^2)) ≤ _ by
    exact add_le_of_nonpos_right (sub_nonpos.mpr b))
  apply le_of_eq
  have h0 := hp 0
  have h3 := hp 3
  have hj : 0 < J p M o := by unfold J; positivity
  simp [weighted,motion,cc,ch,loss5]
  field_simp
  ring

#print axioms low_fees
end Partition
end
end GlobalEnvZ.Crossing.Net
