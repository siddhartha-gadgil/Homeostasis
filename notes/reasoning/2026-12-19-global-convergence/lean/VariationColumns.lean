import VariationSigned
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

theorem flux {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    b * ((sign y-sign x)*x) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hb (by rw [sub_mul,signed]; exact sub_nonpos.mpr (upper _ _))

theorem head_bound {a b m : ℝ} (hm : 0 < m) (hb : b < a+m)
    {x s B : ℝ} (p : 0 < B) (h : 2*|x| ≤ B) :
    (a-b)*((sign s-sign x)*x) < m*B := by
  rcases le_or_gt b a with l|l
  · exact (flux (sub_nonneg.mpr l) x s).trans_lt (mul_pos hm p)
  have t : -(sign s*x) ≤ |x| := by simpa using upper s (-x)
  rw [sub_mul (sign s),signed]
  linarith [mul_le_mul_of_nonneg_left (show |x|-sign s*x ≤ B by linarith)
    (sub_nonneg.mpr l.le),mul_lt_mul_of_pos_right hb p]

theorem balance (hk : ∀ i, 0 < k i) (hm : 0 < m) {u : Bundle} (pos : ∀ i, 0 < u.1 i)
    (rm : u.2 (H-A) = 0) (link : action k m E R u (H-A) = 0)
    {c θ : ℝ} (cp : 0 ≤ c) (hc : c ≤ 1) (th : 0 ≤ θ)
    (e : θ*k 10 = k 10 - c*k 0) (fast : k 7*θ < k 0+m) (nz : 0 < total c u.2) :
    action k m E R u (face c u.2) < m*total c u.2 := by
  obtain ⟨a,b,d,f,_,j⟩ := basic (k := k) (m := m) (E := E) (R := R) rm
  have eq := split hk rm link e
  rw [eq] at f
  have i := j c
  rw [eq] at i
  have lin (x y : Species) : action k m E R u (x+y) =
      action k m E R u x + action k m E R u y := by simp [action]; ring
  have sc (x : Species) : action k m E R u (sign (u.2 x) • x) =
      sign (u.2 x) * action k m E R u x := by simp [action]; ring
  simp only [face,lin,sc,a,b,d,f,i]
  have h0 := head_bound (a := k 0) hm fast (s := u.2 (s c)) nz (half hk rm link hc)
  have h1 := flux (hk 1).le (u.2 p) (u.2 l)
  have h2 := flux (hk 2).le (u.2 l) (u.2 p)
  have h3 := flux (hk 3).le (u.2 l) (u.2 r)
  have h4 := flux (hk 4).le (u.2 r) (u.2 l)
  have h5 := flux (mul_nonneg (hk 5).le (pos 4).le) (u.2 g) (u.2 r)
  have h6 := flux (add_nonneg (hk 6).le (mul_nonneg (mul_nonneg cp (hk 5).le) (pos 3).le))
    (u.2 g) (u.2 (s c))
  have h7 := flux (hk 7).le (u.2 (s c)) (u.2 g)
  have h8 := flux (mul_nonneg (hk 7).le th) (u.2 p) (u.2 g)
  have h9 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (hk 5).le)
    (pos 3).le) (show 0 ≤ sign (u.2 g)*u.2 g by rw [signed]; exact abs_nonneg _)
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

#print axioms balance

end Removal
end Binding
end
end GlobalEnvZ.Variation
