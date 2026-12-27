import NetPartitionEdge
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

theorem at_center (l d i n z : ℝ) (v : Vec) :
    fee sample l d i n z v = RatioCube.priceAt l d i n z v := by
  have e : nullDir sample = RatioCube.axis := by
    ext j; fin_cases j <;> norm_num [nullDir,RatioCube.axis,sample,X,Y,U]
  have f : dual sample l = RatioCube.dual l := by
    ext j; fin_cases j <;> norm_num [dual,RatioCube.dual,sample,Wide.left,amount,X] <;> ring
  have a : RatioCube.dual l 5/RatioCube.axis 5 = (5/2-2*l)/600 := by
    norm_num [RatioCube.dual,RatioCube.axis]
    ring
  unfold fee weightsAt
  rw [e,f,a]
  rfl

theorem splice_zero (u w : Vec) (h : w 0 = u 0) :
    splice 0 u w = ![w 0,u 1,u 2,w 3,w 4,w 5] := by
  ext j; fin_cases j <;> simp [splice,h]

theorem at_zero (l d i n z : ℝ) (v : Vec) :
    priceAt sample 0 l d i n z v = RatioCube.Limit.priceAt l d i n z v := by
  unfold priceAt
  rw [at_center,splice_zero _ _ (by rfl)]
  exact RatioCube.Load.splice l d i n z v

theorem agree (l d i n z m M o r y : ℝ) (v : Vec) :
    loss sample 1 l d i n z m M o r y v = RatioCube.loss l d i n z m M o r y v := by
  have a : motion sample 1 l d m M o r y v = RatioCube.motion l d m M o r y v := by
    ext j; fin_cases j <;> norm_num [motion,F,J,sample,RatioCube.motion] <;> ring_nf <;> simp
  unfold loss
  rw [one,at_center,a]
  rfl

theorem agree_zero (l d i n z m M o r y : ℝ) (v : Vec) :
    loss sample 0 l d i n z m M o r y v = RatioCube.Limit.loss l d i n z m M o r y v := by
  have a : motion sample 0 l d m M o r y v = RatioCube.Limit.motion l d m M o r y v := by
    ext j; fin_cases j <;> norm_num [motion,F,J,sample,RatioCube.Limit.motion] <;> ring_nf <;> simp
  unfold loss
  rw [at_zero,a]
  rfl

#print axioms agree
#print axioms agree_zero
end Partition
end
end GlobalEnvZ.Crossing.Net
