import NetRatioCubeLoadScale
import NetRatioCubeLimitFees
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace RatioCube.Load
open Coupled Coupled.Wide Profile Cube

def trim (m M o a : ℝ) (w u : Vec) :=
  cx M o*w 0*u 0+88/(1+a)*w 1*u 1+39/(1+a)*w 2*u 2+cc m M o*w 3*u 3+
  ch m M o*w 4*u 4+w 5*u 5

set_option maxHeartbeats 1800000 in
theorem combine {a : ℝ} (ha : 0 ≤ a) (l d m M o r y : ℝ) (v : Vec) :
    (1+a)*trim m M o a v (move l d m M o r y a v) =
    weighted m M o v (motion l d m M o r y v) +
    a*weighted m M o v (Limit.motion l d m M o r y v) := by
  have h : 1+a ≠ 0 := by positivity
  simp [trim,weighted,move,motion,Limit.motion,Excess.inc,base]
  field_simp
  ring

theorem bound {l d M o r y a : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hm : 0 < m) (hu : m ≤ M) (po : 0 < o) (ho : o ≤ 80*M)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (v : Vec) :
    trim m M o a v (move l d m M o r y a v) + M/2*(v 5)^2 ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (show 0 < 1+a by positivity)
  rw [mul_add,combine ha]
  linarith only [low_fees hr hy le hm hu po ho hl hd v,
    mul_nonpos_of_nonneg_of_nonpos ha (Limit.low_fees hr hy le hm hu po ho hl hd v)]

#print axioms bound
end RatioCube.Load
end
end GlobalEnvZ.Crossing.Net
