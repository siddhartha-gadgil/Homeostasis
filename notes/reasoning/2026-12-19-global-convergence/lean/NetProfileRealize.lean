import NetProfileGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

/-- Choose four release rates and the catalytic removal rate freely. -/
def build (p : Species) (m A D I N O : ℝ) : Nine.Rates :=
  let J := (m*(p 6+p 7)+O*p 7)/p 5
  let F := (J*p 5+m*(p 3+p 5))/p 2
  ![A,(A*p 0+m*(p 0+p 7))/p 1,(D+F+m)*p 2/p 1,D,F,
    (I+J+m)*p 5/(p 3*p 4),I,J,(N+O+m)*p 7/(p 0*p 6),N,O]

set_option maxHeartbeats 1300000 in
theorem realize (hp : ∀ j, 0 < p j) (tx : envzCons p = ![E,R])
    {A D I N O : ℝ} (hm : 0 < m) (ha : 0 < A) (hd : 0 < D)
    (hi : 0 < I) (hn : 0 < N) (ho : 0 < O) :
    (∀ j, 0 < build p m A D I N O j) ∧ Growth.PositiveSteady (build p m A D I N O) m E R p := by
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have p6 := hp 6
  have p7 := hp 7
  have te : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun tx 0
  have tr : p 4+p 5+p 6+p 7 = R := congrFun tx 1
  refine ⟨?_,hp,?_⟩
  · intro j; fin_cases j <;> simp [build] <;> positivity
  unfold Growth.Steady
  rw [envz_field,← te,← tr]
  intro j; fin_cases j <;> simp [build] <;> field_simp <;> ring

#print axioms realize
end Profile
end
end GlobalEnvZ.Crossing.Net
