import VariationSlowSign
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

def j := Z-C
def mass (a : ℝ) (z : Covector Species) :=
  (2-a)*|z p| + |z l| + |z r| + |z g| + |z j|

def normal (a : ℝ) (z : Covector Species) : Species :=
  ((2-a)*sign (z p)) • p + sign (z l) • l + sign (z r) • r + sign (z g) • g + sign (z j) • j

def slow (k : Nine.Rates) (m : ℝ) :=
  (1-k 0/k 10)*k 2 < k 3+k 4+m

theorem slow_rows {u : Bundle} (rm : u.2 (H-A) = 0)
    (hk : ∀ i, 0 < k i) (a : ℝ) (e : a*k 10 = k 0)
    (link : action k m E R u (H-A) = 0)
    (dep : action k m E R u (U-a • p) = 0) :
    u.2 l + u.2 r + u.2 g + u.2 j = -a*u.2 p ∧
    a * action k m E R u p = (k 5*u.1 3)*u.2 g ∧
    action k m E R u j = k 0*u.2 p + action k m E R u p +
      k 6*u.2 g - k 7*u.2 j := by
  obtain ⟨_,_,_,_,b,x⟩ := basic (k := k) (m := m) (E := E) (R := R) rm
  have uu : u.2 U = a*u.2 p := by
    rw [b,sub_eq_zero] at link
    apply mul_left_cancel₀ (hk 10).ne'
    rw [link,← mul_assoc,mul_comm (k 10),e]
  have du : action k m E R u U = (k 5*u.1 3)*u.2 g := by
    rw [action,jac,map_add,map_add,map_sub,map_smul,map_smul,map_smul,rm,(columns k).2.1]
    simp [U,g]
  refine ⟨?_,?_,?_⟩
  · simp [l,r,g,j,uu]; ring
  · rw [← du]
    simp only [action,map_sub,map_smul,smul_eq_mul] at dep ⊢
    linarith
  have y : action k m E R u j = action k m E R u (s 0) + action k m E R u p := by
    simp [j,s,p,action]
    ring
  rw [y,x]
  unfold j
  ring

theorem size {z : Covector Species} {a : ℝ} (ap : 0 < a) (al : a ≤ 1)
    (e : z l + z r + z g + z j = -a*z p) :
    2*|z l| ≤ mass a z ∧ total 0 z ≤ 2*mass a z := by
  have h := congrArg (fun v => sign (z l)*v) e
  simp only [mul_add,signed] at h
  have b (x : ℝ) : -(sign (z l)*x) ≤ |x| := by simpa using upper (z l) (-x)
  have aa := mul_le_mul_of_nonneg_left (b (z p)) ap.le
  have ac := mul_le_mul_of_nonneg_right al (abs_nonneg (z p))
  have eq : z (s 0) = z j-z p := by simp [s,j,p]
  unfold total mass
  rw [eq]
  constructor
  · linarith [b (z r),b (z g),b (z j),abs_nonneg (z p)]
  linarith [abs_sub (z j) (z p),abs_nonneg (z l),abs_nonneg (z r),abs_nonneg (z g),abs_nonneg (z j)]

#print axioms slow_rows

theorem slow_balance (hk : ∀ i, 0 < k i) (hm : 0 < m) {u : Bundle} (pos : ∀ i, 0 < u.1 i)
    (rm : u.2 (H-A) = 0) (link : action k m E R u (H-A) = 0)
    (a : ℝ) (ap : 0 < a) (al : a ≤ 1) (e : a*k 10 = k 0)
    (dep : action k m E R u (U-a • p) = 0)
    (bound : (1-a)*k 2 < k 3+k 4+m) (nz : 0 < mass a u.2) :
    action k m E R u (normal a u.2) < m*mass a u.2 := by
  obtain ⟨sum,d,jr⟩ := slow_rows rm hk a e link dep
  obtain ⟨pr,lr,rr,gr,_⟩ := basic (k := k) (m := m) (E := E) (R := R) rm
  have z := signed_bound (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) hm
    (mul_pos (hk 5) (pos 3)) ap al nz (size ap al sum).1 bound sum pr d
  have lin (x y : Species) : action k m E R u (x+y) =
      action k m E R u x + action k m E R u y := by simp [action]; ring
  have sc (b : ℝ) (x : Species) : action k m E R u (b • x) =
      b * action k m E R u x := by simp [action]; ring
  simp only [normal,lin,sc,lr,rr,gr,jr]
  have h1 := flux (mul_pos (hk 5) (pos 4)).le (u.2 g) (u.2 r)
  have h2 := flux (hk 6).le (u.2 g) (u.2 j)
  have h3 := flux (hk 7).le (u.2 j) (u.2 g)
  rw [← signed (u.2 g)] at z
  unfold j at *
  linarith only [z,h1,h2,h3,congrArg (fun x => sign (u.2 l)*x) pr]

#print axioms slow_balance

end Removal
end Binding
end
end GlobalEnvZ.Variation
