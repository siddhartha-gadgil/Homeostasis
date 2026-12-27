import NetClosedProfileLines
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition

variable {d i n z o r y : ℝ}
theorem triangle (hp : 0 < amount p) (hr : 0 < r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (h : corners p 1 1 0 0 0 1 0 0 1) (a : strict p 0 0 0 1 1 (amount p) 0) :
    strict p 0 0 0 1 1 r y := by
  intro v hv
  have b := h.1 v
  have c := h.2.2 v
  apply pos_of_mul_pos_right _ hp.le
  apply lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr le) b) (mul_pos hr (a v hv)))
    (mul_nonneg hy c))
  apply le_of_eq
  unfold Partition.loss
  generalize Partition.priceAt p 1 1 0 0 0 1 v = u
  norm_num [pairing,Partition.motion,Partition.J,Partition.F,scaled]
  ring

theorem inside (hp : 0 < amount p) (ok : boxes p) (hr : 0 < r) (hy : 0 ≤ y) (le : r+y ≤ amount p)
    (a : strict p 0 0 0 1 1 (amount p) 0)
    (hd : d ∈ Ico (0:ℝ) 1) (hi : i ∈ Ico (0:ℝ) 1) (hn : n ∈ Ico (0:ℝ) 1)
    (hz : z ∈ Ioc (0:ℝ) 1) (ho : 0 < o) :
    strict p d i n z o r y := by
  have e (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (w : ℝ) (hw : w ∈ ({0,1} : Set ℝ))
      (u : ℝ) (hu : u ∈ ({0,1} : Set ℝ)) :
      Partition.valid p 1 1 x w u z 0 0 1 r y := by
    obtain ⟨q,b⟩ := ok 1 (by simp) 1 (by simp) x hx w hw u hu
    exact Partition.time ⟨hz.1.le,hz.2⟩ (region hp hr.le hy le q.1) (region hp hr.le hy le b.1)
  have h : Hard p 1 1 d i n z 0 0 1 r y := by
    apply lineD hd
    · apply lineI hi
      · apply lineN hn
        · obtain ⟨q,b⟩ := ok 1 (by simp) 1 (by simp) 0 (by simp) 0 (by simp) 0 (by simp)
          exact lineZ hz (region hp hr.le hy le q.1) (triangle hp hr hy le b.1 a)
        exact e _ (by simp) _ (by simp) _ (by simp)
      apply Partition.lineN ⟨hn.1,hn.2.le⟩ <;> apply e <;> simp
    apply Partition.lineI ⟨hi.1,hi.2.le⟩ <;> apply Partition.lineN ⟨hn.1,hn.2.le⟩ <;>
      apply e <;> simp
  intro v hv
  apply lt_of_lt_of_le (mul_pos ho (h v hv))
  apply le_of_eq
  unfold Partition.loss
  generalize Partition.priceAt p 1 1 d i n z v = u
  norm_num [pairing,Partition.motion,Partition.J,Partition.F]
  ring

#print axioms inside
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
