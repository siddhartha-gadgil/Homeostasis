import VariationDetect
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal
def p := Z-A
def r := -T
def l := T-Z
def g := C-U
def s (c : ℝ) := A-C+c • U

def fast (k : Nine.Rates) (m : ℝ) : Prop :=
  k 7*(k 10-k 0) < (k 0+m)*k 10

theorem scale (hk : ∀ i, 0 < k i) (hm : 0 < m) (f : fast k m) :
    ∃ c θ : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ θ ∧
      θ*k 10 = k 10 - c*k 0 ∧ k 7*θ < k 0+m := by
  by_cases e : k 0 ≤ k 10
  · refine ⟨1,(k 10-k 0)/k 10,zero_le_one,le_rfl,div_nonneg (sub_nonneg.mpr e) (hk _).le,?_,?_⟩
    · rw [div_mul_cancel₀ _ (hk 10).ne',one_mul]
    rw [← mul_div_assoc,div_lt_iff₀ (hk 10)]
    exact f
  refine ⟨k 10/k 0,0,(div_pos (hk _) (hk _)).le,(div_le_one (hk _)).mpr (le_of_not_ge e),
    le_rfl,?_,?_⟩
  · rw [div_mul_cancel₀ _ (hk 0).ne',zero_mul,sub_self]
  rw [mul_zero]
  linarith [hk 0]

theorem basic {u : Bundle} (rm : u.2 (H-A) = 0) :
    action k m E R u p = -(k 0+k 1)*u.2 p+k 2*u.2 l ∧
    action k m E R u l = k 1*u.2 p-(k 2+k 3)*u.2 l+k 4*u.2 r ∧
    action k m E R u r = k 3*u.2 l-k 4*u.2 r+k 5*u.1 4*u.2 g ∧
    action k m E R u g = k 7*u.2 (Z-C)-(k 6+k 5*u.1 3+k 5*u.1 4)*u.2 g ∧
    action k m E R u (H-A) = k 10*u.2 U - k 0*u.2 p ∧
    ∀ c, action k m E R u (s c) =
      k 0*u.2 p - k 7*u.2 (Z-C) + (k 6+c*k 5*u.1 3)*u.2 g := by
  have formula (v : Species) : action k m E R u v = u.2 (linear k v) +
      k 5*(u.1 4*v 3+u.1 3*v 4)*u.2 (C-U) := by
    rw [action,jac,map_add,map_add,map_sub,map_smul,map_smul,map_smul,rm]
    simp
    ring
  have eq := sub_eq_zero.mp ((u.2.map_sub H A).symm.trans rm)
  simp only [formula,p,l,r,s,g,linear,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,Pi.add_apply,
    map_add,map_sub,map_neg,map_smul,smul_eq_mul,eq]
  simp [A,Z,T,H,C,U]
  repeat' first | constructor | intro
  all_goals ring

#print axioms basic

theorem split (hk : ∀ i, 0 < k i) {u : Bundle} (rm : u.2 (H-A) = 0)
    (link : action k m E R u (H-A) = 0) {c θ : ℝ} (e : θ*k 10 = k 10 - c*k 0) :
    u.2 (Z-C) = u.2 (s c) + θ*u.2 p := by
  rw [(basic rm).2.2.2.2.1,sub_eq_zero] at link
  apply mul_left_cancel₀ (hk 10).ne'
  simp only [s,p,map_add,map_sub,map_smul,smul_eq_mul] at link ⊢
  linear_combination -(u.2 Z-u.2 A)*e - c*link

def total (c : ℝ) (z : Covector Species) :=
  |z p| + |z l| + |z r| + |z g| + |z (s c)|

theorem total_pos (hk : ∀ i, 0 < k i) {u : Bundle} (rm : u.2 (H-A) = 0)
    (link : action k m E R u (H-A) = 0) (ne : sensitive u.2) (c : ℝ) :
    0 < total c u.2 := by
  by_contra! h
  unfold total at h
  have h1 := abs_nonneg (u.2 p)
  have h2 := abs_nonneg (u.2 l)
  have h3 := abs_nonneg (u.2 r)
  have h4 := abs_nonneg (u.2 g)
  have h5 := abs_nonneg (u.2 (s c))
  have a : u.2 p = 0 := abs_nonpos_iff.mp (by linarith)
  have b : u.2 l = 0 := abs_nonpos_iff.mp (by linarith)
  have t : u.2 r = 0 := abs_nonpos_iff.mp (by linarith)
  have d : u.2 g = 0 := abs_nonpos_iff.mp (by linarith)
  rw [(basic rm).2.2.2.2.1,a,mul_zero,sub_zero] at link
  have uu := (mul_eq_zero.mp link).resolve_left (hk 10).ne'
  rw [g,map_sub,uu,sub_zero] at d
  rw [r,map_neg,neg_eq_zero] at t
  rw [l,map_sub,t,zero_sub,neg_eq_zero] at b
  rw [p,map_sub,b,zero_sub,neg_eq_zero] at a
  rw [map_sub,a,sub_zero] at rm
  obtain ⟨v,hv,nz⟩ := ne
  apply nz
  rw [expand hv]
  simp [a,b,t,d,rm,uu]

end Removal
end Binding
end
end GlobalEnvZ.Variation
