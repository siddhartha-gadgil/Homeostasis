import NetJointRateReserve
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

def project (k : Nine.Rates) (m : ℝ) (x : Species) (d : ℝ) : Species :=
  ![x 0,Z k m x*d,T k m x*d,P k m x*d,x 4,C k m x*d,x 6*d,H k m x*d]

theorem restore {d : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m) (px : ∀ j, 0 < x j)
    (eq : W k m x*d = U k m x + D k m x*d) :
    Balances k m (project k m x d) := by
  have a := add_pos (add_pos (hk 9) (hk 10)) hm
  have b := hk 7
  have c := hk 5
  have u := px 4
  have t := hk 4
  have z := hk 2
  unfold W U D at eq
  constructor <;> simp [project]
  · linarith only [eq]
  · unfold Z; field_simp
  · unfold T; field_simp
  · unfold C; field_simp
  · unfold P; field_simp
  · unfold H; field_simp

theorem steady (px : ∀ j, 0 < x j) (b : Balances k m x) (tx : envzCons x = ![E,R]) :
    Growth.PositiveSteady k m E R x := by
  have a := congrFun tx 0
  have r := congrFun tx 1
  simp [envzCons] at a r
  refine ⟨px,?_⟩
  unfold Growth.Steady
  rw [envz_field]
  intro j
  fin_cases j <;> simp <;>
    linarith only [b.adp,b.atp,b.input,b.output,b.kinase,b.phosphatase,
      congrArg (fun t => m*t) a,congrArg (fun t => m*t) r]

def update (y : Species) (d : ℝ) : Species :=
  ![y 0,y 1*d,y 2*d,y 3*d,y 4,y 5*d,y 6*d,y 7*d]

theorem projected {d t : ℝ} {y : Species} (ht : 0 ≤ t) (le : t ≤ 1/1000)
    (hd : Within (1+12*t) d 1)
    (h : ∀ j, Within (1+t) (y j) (x j)) :
    ∀ j, Within (1+14*t) (update y d j) (x j) := by
  have a : (1+t)*(1+12*t) ≤ 1+14*t := by
    linarith only [mul_le_mul_of_nonneg_left le ht,ht]
  have b : 1+t ≤ 1+14*t := by linarith
  have g (j : Fin 8) : Within (1+14*t) (y j*d) (x j) := by
    simpa only [mul_one] using ((h j).mul hd).mono a
  intro j
  fin_cases j
  · exact (h 0).mono b
  · exact g 1
  · exact g 2
  · exact g 3
  · exact (h 4).mono b
  · exact g 5
  · exact g 6
  · exact g 7

#print axioms restore
#print axioms steady
end JointRate
end
end GlobalEnvZ.Crossing.Net
