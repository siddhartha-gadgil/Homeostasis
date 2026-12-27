import NetRatioCubeLowRange
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube

def cx (M o : ℝ) := 24000*M/o
def cc (m M o : ℝ) := 200*((o+200*M)/3)/((o+200*M)/3+m)
def ch (m M o : ℝ) := 8000*M/(o+m)

def weighted (m M o : ℝ) (w u : Vec) :=
  cx M o*w 0*u 0+88*w 1*u 1+39*w 2*u 2+cc m M o*w 3*u 3+
  ch m M o*w 4*u 4+w 5*u 5

set_option maxHeartbeats 2000000 in
theorem low_fees {l d M o r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hm : 0 < m) (hu : m ≤ M) (po : 0 < o) (ho : o ≤ 80*M)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (v : Vec) :
    weighted m M o v (motion l d m M o r y v) + M/2*(v 5)^2 ≤ 0 := by
  have a := flat_bound hr hy le hm hu po ho hl hd (v 0) (v 1) (v 2) (v 3) (v 4)
  have pm := hm.trans_le hu
  have b : (40*M-o)*v 4*v 5 ≤ M/2*((v 5)^2+1600*(v 4)^2) := by
    rcases le_total 0 (v 4*v 5) with h|h
    · linarith only [mul_nonneg pm.le (sq_nonneg (v 5-40*v 4)),mul_nonneg po.le h]
    linarith only [mul_nonneg pm.le (sq_nonneg (v 5+40*v 4)),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ho) h]
  apply le_trans _ (neg_nonpos.mpr a)
  apply le_trans _ (show -loss5 l d m M o r y (v 0) (v 1) (v 2) (v 3) (v 4) +
      ((40*M-o)*v 4*v 5-M/2*((v 5)^2+1600*(v 4)^2)) ≤ _ by
    exact add_le_of_nonpos_right (sub_nonpos.mpr b))
  apply le_of_eq
  simp [weighted,motion,cx,cc,ch,loss5]
  field_simp
  ring

#print axioms low_fees
end RatioCube
end
end GlobalEnvZ.Crossing.Net
