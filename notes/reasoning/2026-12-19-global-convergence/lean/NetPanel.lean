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


def block (a j β γ e t u r X Y U C : ℝ) :=
  (5-1/4-25/90)*X^2+(10/3*(u+r)-1/2)*C^2+(γ+e*j)*U^2+(β-21/400*5-1/500+e*j)*Y^2-
    β*X*Y-(β*a)*Y*C-(t+β*j-10/3*r)*U*C-(γ+2*e*j)*U*Y

def Profile (j u β γ e t : ℝ) :=
  (β = 2 ∧ γ = 4/3 ∧ e = 2 ∧ t ∈ Icc (0:ℝ) (4/3)) ∨
  (∃ h ∈ Icc (1/10:ℝ) 1, β = 3/2 ∧ γ = t*h ∧ e = 3/2*h ∧ t = 2-3/2*u-3/2*j)

def shape (slow : Bool) (a j b u r X Y U C : ℝ) :=
  if slow then
    let h := 1/10+9/10*b
    let t := 2-3/2*u-3/2*j
    block a j (3/2) (t*h) (3/2*h) t u r X Y U C
  else block a j 2 (4/3) 2 (4/3*b) u r X Y U C

set_option maxHeartbeats 12000000 in
theorem vertices (slow : Bool) {a j b u r : ℝ}
    (ha : (a = 0 ∧ j = 0) ∨ (a = 7/6 ∧ j = 0) ∨ (a = 0 ∧ j = 7/6))
    (hb : b = 0 ∨ b = 1)
    (h : (u = 1 ∧ r = 0) ∨ (u = 0 ∧ r = 5/8) ∨ (u = 0 ∧ r = 1))
    (X Y U C : ℝ) : 0 ≤ shape slow a j b u r X Y U C := by
  cases slow <;> simp only [shape, Bool.false_eq_true, ite_false, ite_true, block] <;>
    apply four <;> rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hb with rfl|rfl <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Four]

set_option maxHeartbeats 3000000 in
theorem panel {a j β γ e t u r : ℝ} (ha : 0 ≤ a) (hj : 0 ≤ j) (ht : a+j ≤ 7/6)
    (hb : Profile j u β γ e t)
    (nu : 0 ≤ u) (hr : u+r ≤ 1) (lr : 5/8*(1-u) ≤ r)
    (X Y U C : ℝ) : 0 ≤ block a j β γ e t u r X Y U C := by
  have row (s : Bool) (a j b : ℝ)
      (x : (a = 0 ∧ j = 0) ∨ (a = 7/6 ∧ j = 0) ∨ (a = 0 ∧ j = 7/6)) (y : b = 0 ∨ b = 1) :
      0 ≤ shape s a j b u r X Y U C := by
    have l := mul_nonneg nu (vertices s x y (Or.inl ⟨rfl,rfl⟩) X Y U C)
    have m := mul_nonneg (sub_nonneg.mpr hr)
      (vertices s x y (Or.inr (Or.inl ⟨rfl,rfl⟩)) X Y U C)
    have h := mul_nonneg (sub_nonneg.mpr lr)
      (vertices s x y (Or.inr (Or.inr ⟨rfl,rfl⟩)) X Y U C)
    cases s <;> simp only [shape, Bool.false_eq_true, ite_false, ite_true, block] at l m h ⊢ <;>
      linarith only [l,m,h]
  have col (s : Bool) (b : ℝ) (y : b = 0 ∨ b = 1) : 0 ≤ shape s a j b u r X Y U C := by
    have l := mul_nonneg (sub_nonneg.mpr ht) (row s 0 0 b (Or.inl ⟨rfl,rfl⟩) y)
    have m := mul_nonneg ha (row s (7/6) 0 b (Or.inr (Or.inl ⟨rfl,rfl⟩)) y)
    have h := mul_nonneg hj (row s 0 (7/6) b (Or.inr (Or.inr ⟨rfl,rfl⟩)) y)
    cases s <;> simp only [shape, Bool.false_eq_true, ite_false, ite_true, block] at l m h ⊢ <;>
      linarith only [l,m,h]
  rcases hb with ⟨rfl,rfl,rfl,hl,hu⟩|⟨v,⟨hl,hu⟩,rfl,rfl,rfl,rfl⟩
  · have l := mul_nonneg (sub_nonneg.mpr hu) (col false 0 (Or.inl rfl))
    have h := mul_nonneg hl (col false 1 (Or.inr rfl))
    simp only [shape, Bool.false_eq_true, ite_false, block] at l h ⊢
    linarith only [l,h]
  have l := mul_nonneg (sub_nonneg.mpr hu) (col true 0 (Or.inl rfl))
  have h := mul_nonneg (sub_nonneg.mpr hl) (col true 1 (Or.inr rfl))
  simp only [shape, ite_true, block] at l h ⊢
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
