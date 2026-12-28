import NetSlowCoreBoundaryGramAffine
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

theorem triangle {C : Set Species} (h : Convex ℝ C) (x u v : Species)
    {M a b : ℝ} (p : 0 < M) (na : 0 ≤ a) (nb : 0 ≤ b) (ab : a+b ≤ M)
    (z : x ∈ C) (l : x + M • u ∈ C) (r : x + M • v ∈ C) :
    x + (a • u + b • v) ∈ C := by
  by_cases e : a+b = 0
  · rw [show a = 0 by linarith,show b = 0 by linarith,zero_smul,zero_smul,add_zero,add_zero]
    exact z
  have t : 0 < a+b := lt_of_le_of_ne (add_nonneg na nb) (Ne.symm e)
  have i := h l r (div_nonneg na t.le) (div_nonneg nb t.le)
    (by rw [← add_div,div_self e])
  have j := h z i (sub_nonneg.mpr ((div_le_one p).mpr ab)) (div_nonneg t.le p.le)
    (sub_add_cancel 1 _)
  convert j using 1
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  ring

def donor (a p : ℝ) : Species := ![a,0,0,p,0,0,0,0]
def substrate (r y : ℝ) : Species := ![0,0,0,0,r,0,y,0]

def tips (M : ℝ) : Set (ℝ × ℝ) := {(0,0),(M,0),(0,M)}

theorem nine_cover {C : Set Species} (h : Convex ℝ C) (he : 0 < E) (hr : 0 < R)
    (test : ∀ a ∈ tips E, ∀ b ∈ tips R, donor a.1 a.2 + substrate b.1 b.2 ∈ C)
    (hx : x ∈ pool E R) : reactants x ∈ C := by
  have nn (i) : 0 ≤ x i := hx.1 i
  have p : x 0 + x 3 ≤ E := by
    have j : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
    linarith only [j,nn 1,nn 2,nn 5,nn 7]
  have q : x 4 + x 6 ≤ R := by
    have j : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
    linarith only [j,nn 5,nn 7]
  have d (a b : ℝ) : a • donor 1 0 + b • donor 0 1 = donor a b := by
    ext i; fin_cases i <;> simp [donor]
  have s (a b : ℝ) : a • substrate 1 0 + b • substrate 0 1 = substrate a b := by
    ext i; fin_cases i <;> simp [substrate]
  have sd (a : ℝ) : substrate a 0 = a • substrate 1 0 := by simpa using (s a 0).symm
  have sy (a : ℝ) : substrate 0 a = a • substrate 0 1 := by simpa using (s 0 a).symm
  have dd (a : ℝ) : donor a 0 = a • donor 1 0 := by simpa using (d a 0).symm
  have dy (a : ℝ) : donor 0 a = a • donor 0 1 := by simpa using (d 0 a).symm
  have t (a) (ha : a ∈ tips E) := triangle h (donor a.1 a.2) (substrate 1 0) (substrate 0 1)
    hr (nn 4) (nn 6) q (by simpa [sd 0,sd R,sy R] using test a ha (0,0) (by simp [tips]))
      (by simpa [sd 0,sd R,sy R] using test a ha (R,0) (by simp [tips]))
      (by simpa [sd 0,sd R,sy R] using test a ha (0,R) (by simp [tips]))
  simp_rw [s] at t
  have j := triangle h (substrate (x 4) (x 6)) (donor 1 0) (donor 0 1)
    he (nn 0) (nn 3) p (by simpa [dd 0,dd E,dy E] using t (0,0) (by simp [tips]))
      (by simpa [dd 0,dd E,dy E,add_comm] using t (E,0) (by simp [tips]))
      (by simpa [dd 0,dd E,dy E,add_comm] using t (0,E) (by simp [tips]))
  rw [d,show substrate (x 4) (x 6) + donor (x 0) (x 3) = reactants x by
    ext i; fin_cases i <;> simp [substrate,donor,reactants]] at j
  exact j

end Rim
#print axioms Rim.nine_cover
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
