import NetPartitionScale
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def correction (p : Species) (L : ℝ) :=
  Cube.adjust 1 0 (damp L (p 4) (p 5) 0) (damp L (p 6) (p 7) 0)

theorem compose (p : Species) (L o d i n : ℝ) (v : Vec) :
    correction p L (Cube.adjust o d i n v) =
    Cube.adjust o d (damp L (p 4) (p 5) i) (damp L (p 6) (p 7) n) v := by
  ext j
  fin_cases j <;> simp [correction,Cube.adjust,damp,mul_assoc]

set_option maxHeartbeats 3000000 in
theorem change_units {L b o : ℝ} (hp : ∀ j, 0 < p j) (hl : 1 ≤ L) (hb : p 3 ≤ b)
    (hm : 0 < m) (ho : 0 < o) (l d r y : ℝ) (v : Vec) :
    motion p (frac p L b m o) l d m (m*L) o (r/L*p 3/b) (y/L) (RatioCube.units L v) =
    trim (frac p L b m o) (correction p L (Cube.motion (stretch p L b) l d m o r y v)) := by
  have pb := (hp 3).trans_le hb
  have pl : 0 < L := by linarith
  have e := (frac_spec hp hl hb hm ho).2
  have j : (o*(stretch p L b 7)+m*(stretch p L b 6+stretch p L b 7))/stretch p L b 5 =
      J p (m*L) o := by simp [stretch,J]; ring
  unfold Cube.motion
  rw [j]
  unfold Excess.flux at e
  generalize frac p L b m o = t at *

  simp [stretch] at e
  ext i
  fin_cases i <;> simp [motion,trim,correction,Cube.adjust,damp,stretch,RatioCube.units]
  · linear_combination -(p 2/p 1*(v 0-v 1)+d*(v 2-v 1))*e
  · linear_combination -(v 1-v 2)*e
  · have w := block hl (hp 4) (hp 5) pb (J p (m*L) o+m) r (-(v 2+v 3)) (-v 5) (v 3)
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    convert w using 1
    · field_simp
      ring
    · ring
  · exact block hl (hp 6) (hp 7) (hp 0) (o+m) y (v 0-v 4) (v 5) (v 4)
  · field_simp

#print axioms change_units
end Partition
end
end GlobalEnvZ.Crossing.Net
