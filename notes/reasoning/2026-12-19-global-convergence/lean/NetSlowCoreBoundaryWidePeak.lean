import NetSlowCoreBoundaryWideBox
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
namespace Wide

theorem at_peak (c : Core k m E R S) (hx : x ∈ S) :
    ∃ w ∈ S, x 3 ≤ w 3 ∧ velocity k m E R w 3 = 0 := by
  obtain ⟨w,hw,mx⟩ := c.compact.exists_isMaxOn ⟨x,hx⟩
    (continuous_apply (3 : Fin 8)).continuousOn
  refine ⟨w,hw,mx hx,?_⟩
  obtain ⟨g,hg,mem,dg⟩ := c.lift w hw
  have loc : IsLocalMax (fun t => g t 3) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact mx (mem t)
  have der := hasDerivAt_pi.mp (dg 0) 3
  rw [hg] at der
  exact loc.hasDerivAt_eq_zero der

theorem output (par : legal (k,m,E,R)) (c : Core k m E R S)
    (hw : m = 0 → ∀ w ∈ S, 0 < Critical.W k w) (hx : x ∈ S) :
    x 6 ≤ ceilingY k E ∧ R-E-ceilingY k E ≤ x 4 := by
  have n (i) : 0 ≤ x i := c.nonneg _ hx i
  have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (c.totals _ hx) 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun (c.totals _ hx) 1
  have t : mobile x ≤ E := by unfold mobile; linarith only [e,n 3,n 5]
  have j : x 6 ≤ ceilingY k E := (SlowCore.active par.1 par.2.2.1 par.2.1 c hw _ hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (Cut.factor_pos par.1).le))
  exact ⟨j,by linarith only [e,r,j,n 0,n 1,n 2,n 3]⟩

theorem capture_bound (par : legal (k,m,E,R)) (c : Core k m E R S)
    (hw : m = 0 → ∀ w ∈ S, 0 < Critical.W k w) (hx : x ∈ S)
    {M : ℝ} (pm : 0 < M) (h4 : k 4 ≤ M) (h6 : k 6 ≤ M)
    {B : ℝ} (pb : 0 < B)
    (bound : k 5*E ≤ B ∨ M*E ≤ B*(R-E-ceilingY k E)) : k 5*x 3 ≤ B := by
  have b := par.1 5
  rcases bound with small|large
  · have n (i) : 0 ≤ x i := c.nonneg _ hx i
    have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (c.totals _ hx) 0
    apply le_trans _ small
    exact mul_le_mul_of_nonneg_left (by linarith only [e,n 0,n 1,n 2,n 5,n 7]) b.le
  obtain ⟨w,hw',mx,d⟩ := at_peak c hx
  have n (i) : 0 ≤ w i := c.nonneg _ hw' i
  have e : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (c.totals _ hw') 0
  have r := (output par c hw hw').2
  have u := large.trans (mul_le_mul_of_nonneg_left r pb.le)
  have pw : 0 < w 4 := pos_of_mul_pos_right ((mul_pos pm par.2.2.1).trans_le u) pb.le
  apply le_trans (mul_le_mul_of_nonneg_left mx b.le)
  apply le_of_mul_le_mul_right _ pw
  have cap : w 2 + w 5 ≤ E := by linarith only [e,n 0,n 1,n 3,n 7]
  simp [velocity,envz_field] at d
  linarith only [d,mul_nonneg par.2.1 (n 3),u,mul_le_mul_of_nonneg_left cap pm.le,
    mul_le_mul_of_nonneg_right h4 (n 2),mul_le_mul_of_nonneg_right h6 (n 5)]

end Wide
end Rim
#print axioms Rim.Wide.capture_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
