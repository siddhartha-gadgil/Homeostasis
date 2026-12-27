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

def Profile (β γ e t : ℝ) :=
  (β = 2 ∧ γ = 4/3 ∧ e = 2 ∧ t ∈ Icc (0:ℝ) (4/3)) ∨
  (β = 1 ∧ γ = 11/9*e ∧ t = 11/9 ∧ e ∈ Icc (2/5:ℝ) 1)

set_option maxHeartbeats 12000000 in
theorem vertices {a j β γ e t u r : ℝ} (ha : (a = 0 ∧ j = 0) ∨ (a = 7/6 ∧ j = 0) ∨ (a = 0 ∧ j = 7/6))
    (hb : (β = 2 ∧ γ = 4/3 ∧ e = 2 ∧ (t = 0 ∨ t = 4/3)) ∨
        (β = 1 ∧ γ = 11/9*e ∧ t = 11/9 ∧ (e = 2/5 ∨ e = 1)))
    (h : (u = 1 ∧ r = 0) ∨ (u = 0 ∧ r = 5/8) ∨ (u = 0 ∧ r = 1))
    (X Y U C : ℝ) : 0 ≤ block a j β γ e t u r X Y U C := by
  unfold block
  apply four
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl,rfl,rfl|rfl⟩|⟨rfl,rfl,rfl,rfl|rfl⟩ <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Four]

theorem panel {a j β γ e t u r : ℝ} (ha : 0 ≤ a) (hj : 0 ≤ j) (ht : a+j ≤ 7/6)
    (hb : Profile β γ e t)
    (nu : 0 ≤ u) (hr : u+r ≤ 1) (lr : 5/8*(1-u) ≤ r)
    (X Y U C : ℝ) : 0 ≤ block a j β γ e t u r X Y U C := by
  have row (a j β γ e t : ℝ) (x : (a = 0 ∧ j = 0) ∨ (a = 7/6 ∧ j = 0) ∨ (a = 0 ∧ j = 7/6))
      (y : (β = 2 ∧ γ = 4/3 ∧ e = 2 ∧ (t = 0 ∨ t = 4/3)) ∨
        (β = 1 ∧ γ = 11/9*e ∧ t = 11/9 ∧ (e = 2/5 ∨ e = 1))) :
      0 ≤ block a j β γ e t u r X Y U C := by
    have l := mul_nonneg nu (vertices x y (Or.inl ⟨rfl,rfl⟩) X Y U C)
    have m := mul_nonneg (sub_nonneg.mpr hr)
      (vertices x y (Or.inr (Or.inl ⟨rfl,rfl⟩)) X Y U C)
    have h := mul_nonneg (sub_nonneg.mpr lr)
      (vertices x y (Or.inr (Or.inr ⟨rfl,rfl⟩)) X Y U C)
    unfold block at l m h ⊢
    linarith only [l,m,h]
  have col (a j : ℝ) (x : (a = 0 ∧ j = 0) ∨ (a = 7/6 ∧ j = 0) ∨ (a = 0 ∧ j = 7/6)) : 0 ≤ block a j β γ e t u r X Y U C := by
    rcases hb with ⟨rfl,rfl,rfl,hl,hu⟩|⟨rfl,rfl,rfl,hl,hu⟩
    · have l := mul_nonneg (sub_nonneg.mpr hu) (row a j 2 (4/3) 2 0 x (Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩))
      have h := mul_nonneg hl (row a j 2 (4/3) 2 (4/3) x (Or.inl ⟨rfl,rfl,rfl,Or.inr rfl⟩))
      unfold block at l h ⊢
      linarith only [l,h]
    have l := mul_nonneg (sub_nonneg.mpr hu)
      (row a j 1 (11/9*(2/5)) (2/5) (11/9) x (Or.inr ⟨rfl,rfl,rfl,Or.inl rfl⟩))
    have h := mul_nonneg (sub_nonneg.mpr hl)
      (row a j 1 (11/9*1) 1 (11/9) x (Or.inr ⟨rfl,rfl,rfl,Or.inr rfl⟩))
    unfold block at l h ⊢
    linarith only [l,h]
  have l := mul_nonneg (sub_nonneg.mpr ht) (col 0 0 (Or.inl ⟨rfl,rfl⟩))
  have m := mul_nonneg ha (col (7/6) 0 (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have h := mul_nonneg hj (col 0 (7/6) (Or.inr (Or.inr ⟨rfl,rfl⟩)))
  unfold block at l m h ⊢
  linarith only [l,m,h]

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
