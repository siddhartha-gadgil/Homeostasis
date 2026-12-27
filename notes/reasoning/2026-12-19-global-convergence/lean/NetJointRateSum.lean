import NetJointRateReserve
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

variable {c t E' R' m' : ℝ} {k' : Nine.Rates}

theorem sums (h : ∀ j, Within c (p j) (x j)) (tx : envzCons x = ![E,R]) :
    Within c (envzCons p 0) E ∧ Within c (envzCons p 1) R := by
  have a := congrFun tx 0
  have r := congrFun tx 1
  simp [envzCons] at a r
  rw [← a,← r]
  exact ⟨(((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 5)).add (h 7),
    (((h 4).add (h 5)).add (h 6)).add (h 7)⟩

theorem totals (ht : 0 ≤ t) (le : t ≤ 1/1000)
    (h : ∀ j, Within (1+14*t) (p j) (x j)) (tx : envzCons x = ![E',R'])
    (u : Within (1+t) E' E) (v : Within (1+t) R' R) :
    Dose.nearby (16*t) E R (envzCons p 0) (envzCons p 1) := by
  have a : (1+14*t)*(1+t) ≤ 1+16*t := by
    linarith only [mul_le_mul_of_nonneg_left le ht,ht]
  obtain ⟨i,j⟩ := sums h tx
  exact ⟨((i.trans u).mono a).rel (by positivity),((j.trans v).mono a).rel (by positivity)⟩

theorem back {a b z : ℝ} (ht : 0 ≤ t) (le : t ≤ 1/1000)
    (ha : 0 < a) (h : |b/a-1| ≤ 30*(16*t)) (g : Within (1+14*t) b z) :
    |z/a-1| ≤ 30*(17*t) := by
  have f := abs_le.mp h
  have h1 := (sub_le_iff_le_add.mp f.2)
  have v : |z/a-b/a| ≤ b/a*(14*t) := by
    rw [← sub_div,abs_div,abs_of_pos ha,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (g.symm.rel (by positivity)) ha.le
  have r : b/a*(14*t) ≤ 21*t := by
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 14*t by positivity),
      mul_le_mul_of_nonneg_right le ht,ht]
  exact (abs_sub_le _ (b/a) _).trans (by linarith only [h,v,r,ht])
#print axioms back
end JointRate
end
end GlobalEnvZ.Crossing.Net
