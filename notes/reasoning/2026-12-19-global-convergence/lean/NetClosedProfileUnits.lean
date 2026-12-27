import NetClosedProfileFlow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition
set_option maxHeartbeats 3000000 in
theorem change_units {L b o : ℝ} (hp : ∀ j, 0 < p j) (hl : 1 ≤ L) (hb : p 3 ≤ b)
    {t : ℝ} (e : t*(Excess.flux (stretch p L b) m o+m) = F p m (m*L) o+m) (l d r y : ℝ) (v : Vec) :
    Partition.motion p t l d m (m*L) o (r/L*p 3/b) (y/L) (RatioCube.units L v) =
    trim t (Partition.correction p L (Cube.motion (stretch p L b) l d m o r y v)) := by
  have pb := (hp 3).trans_le hb
  have pl : 0 < L := by linarith
  have j : (o*(stretch p L b 7)+m*(stretch p L b 6+stretch p L b 7))/stretch p L b 5 =
      J p (m*L) o := by simp [stretch,J]; ring
  unfold Cube.motion
  rw [j]
  unfold Excess.flux at e


  simp [stretch] at e
  ext i
  fin_cases i <;> simp [Partition.motion,trim,Partition.correction,Cube.adjust,damp,stretch,RatioCube.units]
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
theorem nonzero {L : ℝ} (hl : 1 ≤ L) (tp : envzCons p = ![E,R])
    (tx : envzCons x = ![E,R]) (ne : x ≠ p) : RatioCube.units L (coords (x-p)) ≠ 0 := by
  intro h
  apply ne
  have pl : 0 < L := by linarith
  have e (j : Fin 6) := congrFun h j
  have u := congrFun (tp.trans tx.symm) 0
  have w := congrFun (tp.trans tx.symm) 1
  simp [envzCons] at u w
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  have f := e 4
  have g := e 5
  simp [RatioCube.units,coords,V,U,Y,X,pl.ne'] at a b c d f g
  ext j
  fin_cases j <;> simp <;> linarith only [a,b,c,d,f,g,u,w]

theorem damp_lt {L a c i : ℝ} (hl : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hi : i ∈ Ico (0:ℝ) 1) : damp L a c i ∈ Ico (0:ℝ) 1 := by
  have pl : 0 < L := by linarith
  refine ⟨(damp_mem hl ha hc ⟨hi.1,hi.2.le⟩).1,?_⟩
  unfold damp
  exact sub_lt_self _ (mul_pos (div_pos (more hl ha hc) (by positivity)) (sub_pos.mpr hi.2))

end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
