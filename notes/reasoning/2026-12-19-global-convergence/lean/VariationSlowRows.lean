import VariationBlend
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

def j := Z-C
def tilt (c : ℝ) := j - c • p
def mass (a c : ℝ) (z : Covector Species) :=
  (2-(a+c))*|z p| + |z l| + |z r| + |z g| + |z (tilt c)|

def normal (a c : ℝ) (z : Covector Species) : Species :=
  ((2-(a+c))*sign (z p)) • p + sign (z l) • l + sign (z r) • r + sign (z g) • g + sign (z (tilt c)) • tilt c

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

theorem size {z : Covector Species} {a c : ℝ} (ap : 0 < a) (cp : 0 ≤ c) (al : a+c ≤ 1)
    (e : z l + z r + z g + z j = -a*z p) :
    2*|z l| ≤ mass a c z ∧ 2*|z p| ≤ mass a c z ∧ total 0 z ≤ 2*mass a c z := by
  have sum : z l + z r + z g + z (tilt c) = -(a+c)*z p := by
    simp only [tilt,map_sub,map_smul,smul_eq_mul]
    linarith
  have tr (x y w t : ℝ) : |x+y+w+t| ≤ |x|+|y|+|w|+|t| := by
    linarith [abs_add_le x y,abs_add_le (x+y) w,abs_add_le (x+y+w) t]
  have h := tr (z l) (z r) (z g) (z (tilt c))
  rw [sum,abs_mul,abs_neg,abs_of_nonneg (add_nonneg ap.le cp)] at h
  have b := tr ((a+c)*z p) (z r) (z g) (z (tilt c))
  rw [show (a+c)*z p+z r+z g+z (tilt c) = -z l by linarith only [sum],
    abs_neg,abs_mul,abs_of_nonneg (add_nonneg ap.le cp)] at b
  have ac := mul_le_mul_of_nonneg_right al (abs_nonneg (z p))
  have eq : z (s 0) = z (tilt c)-(1-c)*z p := by simp [s,j,p,tilt]; ring
  have u := abs_sub (z (tilt c)) ((1-c)*z p)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-c by linarith)] at u
  unfold total mass
  rw [eq]
  refine ⟨by linarith only [ac,b],by linarith only [h],?_⟩
  linarith [mul_nonneg cp (abs_nonneg (z p)),abs_nonneg (z l),abs_nonneg (z r),
    abs_nonneg (z g),abs_nonneg (z (tilt c))]

#print axioms slow_rows

theorem slow_balance (hk : ∀ i, 0 < k i) (hm : 0 < m) {u : Bundle} (pos : ∀ i, 0 < u.1 i)
    (rm : u.2 (H-A) = 0) (link : action k m E R u (H-A) = 0)
    (a c : ℝ) (ap : 0 < a) (cp : 0 ≤ c) (al : a+c ≤ 1) (e : a*k 10 = k 0)
    (dep : action k m E R u (U-a • p) = 0)
    (margin : k 7*c < k 0+m) (bound : (1-(a+c))*k 2 < k 3+k 4+m) (nz : 0 < mass a c u.2) :
    action k m E R u (normal a c u.2) < m*mass a c u.2 := by
  obtain ⟨sum,d,jr⟩ := slow_rows rm hk a e link dep
  obtain ⟨pr,lr,rr,gr,_⟩ := basic (k := k) (m := m) (E := E) (R := R) rm
  have sz := size ap cp al sum
  have eqj : u.2 j = u.2 (tilt c)+c*u.2 p := by simp [tilt]
  have tsum : u.2 l + u.2 r + u.2 g + u.2 (tilt c) = -(a+c)*u.2 p := by
    linarith only [eqj,sum]
  have z := blend_bound (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 7) hm
    (mul_pos (hk 5) (pos 3)) ap cp al nz sz.1 sz.2.1 bound margin tsum pr d
  have jt : action k m E R u (tilt c) = action k m E R u j - c * action k m E R u p := by
    simp [tilt,action]; ring
  rw [eqj] at jr
  rw [show u.2 (Z-C) = _ from eqj] at gr
  have lin (x y : Species) : action k m E R u (x+y) =
      action k m E R u x + action k m E R u y := by simp [action]; ring
  have sc (b : ℝ) (x : Species) : action k m E R u (b • x) =
      b * action k m E R u x := by simp [action]; ring
  simp only [normal,lin,sc,lr,rr,gr,jt,jr]
  have h1 := flux (mul_pos (hk 5) (pos 4)).le (u.2 g) (u.2 r)
  have h2 := flux (hk 6).le (u.2 g) (u.2 (tilt c))
  have h3 := flux (hk 7).le (u.2 (tilt c)) (u.2 g)
  rw [← signed (u.2 g)] at z

  linarith only [z,h1,h2,h3,congrArg (fun x => sign (u.2 l)*x) pr]

#print axioms slow_balance

end Removal
end Binding
end
end GlobalEnvZ.Variation
