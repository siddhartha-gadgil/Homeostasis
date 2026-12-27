import NetProfileCone
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

/-- Allow even a price chosen for a known o, charging only its actual
square-completion cost. The all-phosphorylated corner still obstructs
a uniform extension in the catalytic rate. -/
def adjusted (p : Species) (b : Weights) (e o l d r y X Y U C H : ℝ) :=
  form p b e (delivery p o) (supply p o) l d r y X Y U C H +
    (e^2-(e-o)^2)/2*H^2

theorem price_limit {o : ℝ} (ho : 1400 ≤ o) (e d : ℝ) (b : Weights) :
    ∃ X Y U C H, adjusted sample b e o (98/99) d 0 800 X Y U C H < 0 := by
  let j := delivery sample o
  let f := supply sample o
  let C := (1.01*o+225.2)/j
  have hj : j = (o+200)/3 := by norm_num [j,delivery,sample]; ring
  have hf : f = (o+213)/5 := by norm_num [f,supply,sample]; ring
  have pj : 0 < j := by linarith
  have jc : j*C = 1.01*o+225.2 := mul_div_cancel₀ _ pj.ne'
  have bound : j*C^2 ≤ 3.1*(o+250) := by
    apply (mul_le_mul_iff_right₀ pj).mp
    rw [show j*(j*C^2) = (j*C)^2 by ring,jc,hj]
    linarith only [ho,sq_nonneg o]
  let U : ℝ := 10.07
  have yrow : (f+1)*(5/2*(3-5.02)+d*(U-5.02))+
      (1-d)*(j*C-5.02) = 0 := by unfold U; rw [jc,hf]; ring
  have zrow : f*(5.02-U)+j*C-U = 0 := by unfold U; rw [jc,hf]; ring
  refine ⟨3,5.02,U,C,2,?_⟩
  have q : adjusted sample b e o (98/99) d 0 800 3 5.02 U C 2 =
      200*j*C^2-800*e-2*(e-o)^2 := by
    unfold adjusted form
    generalize hj' : delivery sample o = j' at *
    generalize hf' : supply sample o = f' at *
    rw [show j' = j from hj'.symm,show f' = f from hf'.symm]
    norm_num [sample] at yrow zrow ⊢
    linarith only [congrArg (fun v => b.y*v) yrow,congrArg (fun v => b.u*U*v) zrow]
  exact lt_of_eq_of_lt q (by linarith only [bound,ho,sq_nonneg (e-o+200)])

theorem test_limit {e : ℝ} {b : Weights} (h : test sample 800 e b) : e ≤ 400 := by
  have u := verified (h 0 (by simp) 0 (by simp) 0 (by simp) (0,0) (by simp)) 0 0 0 0 1
  norm_num [form,sample] at u
  by_contra! hi
  nlinarith

#print axioms price_limit
#print axioms test_limit
end Profile
end
end GlobalEnvZ.Crossing.Net
