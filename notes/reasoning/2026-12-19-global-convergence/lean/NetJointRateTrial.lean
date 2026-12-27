import NetJointRate
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

def H (k : Nine.Rates) (m : ℝ) (x : Species) :=
  k 8*x 0*x 6/(k 9+k 10+m)
def C (k : Nine.Rates) (m : ℝ) (x : Species) :=
  (m*x 6+(k 10+m)*H k m x)/k 7
def P (k : Nine.Rates) (m : ℝ) (x : Species) :=
  (k 6+k 7+m)*C k m x/(k 5*x 4)
def T (k : Nine.Rates) (m : ℝ) (x : Species) :=
  ((k 7+m)*C k m x+m*P k m x)/k 4
def Z (k : Nine.Rates) (m : ℝ) (x : Species) :=
  (k 3+k 4+m)*T k m x/k 2

def trial (k : Nine.Rates) (m : ℝ) (x : Species) : Species :=
  ![x 0,Z k m x,T k m x,P k m x,x 4,C k m x,x 6,H k m x]

def U (k : Nine.Rates) (m : ℝ) (x : Species) := (k 0+m)*x 0
def W (k : Nine.Rates) (m : ℝ) (x : Species) := k 1*Z k m x
def D (k : Nine.Rates) (m : ℝ) (x : Species) := m*H k m x

theorem exact_trial (hk : ∀ i, 0 < k i) (hm : 0 < m) (hx : Growth.PositiveSteady k m E R x) :
    trial k m x = x ∧ W k m x = U k m x + D k m x := by
  have b := balances hx
  have h : H k m x = x 7 := by
    unfold H
    rw [← b.phosphatase,mul_div_cancel_left₀ _ (add_pos (add_pos (hk 9) (hk 10)) hm).ne']
  have c : C k m x = x 5 := by
    unfold C
    rw [h,← b.output,mul_div_cancel_left₀ _ (hk 7).ne']
  have p : P k m x = x 3 := by
    unfold P
    rw [c,b.kinase,mul_right_comm,mul_div_cancel_left₀ _ (mul_pos (hk 5) (hx.1 4)).ne']
  have t : T k m x = x 2 := by
    unfold T
    rw [c,p,← b.input,mul_div_cancel_left₀ _ (hk 4).ne']
  have z : Z k m x = x 1 := by
    unfold Z
    rw [t,← b.atp,mul_div_cancel_left₀ _ (hk 2).ne']
  constructor
  · ext j
    fin_cases j <;> simp [trial,z,t,p,c,h]
  unfold W U D
  rw [z,h,b.adp]

#print axioms exact_trial
end JointRate
end
end GlobalEnvZ.Crossing.Net
