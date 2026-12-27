import NetRemainder
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
def Four (x c u y d n q f : ℝ) :=
  let U := u-1/(4*c)*q^2
  0 < x ∧ 0 < c ∧ 0 < U ∧
  0 ≤ y-1/(4*x)*d^2-1/(4*c)*n^2-1/(4*U)*(f+2*(1/(4*c))*n*q)^2

theorem four {x c u y d n q f : ℝ} (test : Four x c u y d n q f) (X Y U C : ℝ) :
    0 ≤ x*X^2+c*C^2+u*U^2+y*Y^2-d*X*Y-n*Y*C-q*U*C-f*U*Y := by
  obtain ⟨px,pc,pu,py⟩ := test
  linarith only [pivot px X (d*Y),pivot pc C (n*Y+q*U),
    pivot pu U ((f+2*(1/(4*c))*n*q)*Y),mul_nonneg py (sq_nonneg Y)]


def block (a b u r X Y U C : ℝ) :=
  (8-1/4-64/90)*X^2+(3*(u+r)-1/2)*C^2+(3/2-2/24)*U^2+(2-21/400*8-1/500)*Y^2-
    2*X*Y-(2*a)*Y*C-(3/2*b-3*r)*U*C-3/2*U*Y

set_option maxHeartbeats 2400000 in
theorem vertices {a b u r : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : (u = 1 ∧ r = 0) ∨ (u = 0 ∧ r = 5/8) ∨ (u = 0 ∧ r = 1))
    (X Y U C : ℝ) : 0 ≤ block a b u r X Y U C := by
  unfold block
  apply four
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Four]

theorem panel {a b u r : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (nu : 0 ≤ u) (hr : u+r ≤ 1) (lr : 5/8*(1-u) ≤ r)
    (X Y U C : ℝ) : 0 ≤ block a b u r X Y U C := by
  have row (a b : ℝ) (x : a = 0 ∨ a = 1) (y : b = 0 ∨ b = 1) :
      0 ≤ block a b u r X Y U C := by
    have l := mul_nonneg nu (vertices x y (Or.inl ⟨rfl,rfl⟩) X Y U C)
    have m := mul_nonneg (sub_nonneg.mpr hr)
      (vertices x y (Or.inr (Or.inl ⟨rfl,rfl⟩)) X Y U C)
    have h := mul_nonneg (sub_nonneg.mpr lr)
      (vertices x y (Or.inr (Or.inr ⟨rfl,rfl⟩)) X Y U C)
    unfold block at l m h ⊢
    linarith only [l,m,h]
  have col (a : ℝ) (x : a = 0 ∨ a = 1) : 0 ≤ block a b u r X Y U C := by
    have l := mul_nonneg (sub_nonneg.mpr hb.2) (row a 0 x (Or.inl rfl))
    have h := mul_nonneg hb.1 (row a 1 x (Or.inr rfl))
    unfold block at l h ⊢
    linarith only [l,h]
  have l := mul_nonneg (sub_nonneg.mpr ha.2) (col 0 (Or.inl rfl))
  have h := mul_nonneg ha.1 (col 1 (Or.inr rfl))
  unfold block at l h ⊢
  linarith only [l,h]

theorem mixed {s : ℝ} (ls : -1 ≤ s) (us : s ≤ 1) (P C U : ℝ) :
    s*P*C ≤ 1/2*P^2+1/2*C^2 ∧ s*P*C-P*U ≤ 1/2*P^2+C^2+U^2 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr us) (sub_nonneg.mpr ls)) (sq_nonneg C)
  constructor
  · linarith only [sq_nonneg (P-s*C),h]
  · linarith only [sq_nonneg (P-2*s*C),sq_nonneg (P+2*U),h]


#print axioms vertices
end Wide
#print axioms Wide.panel
end
end GlobalEnvZ.Crossing.Net
