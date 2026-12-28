import NetSlowCoreBoundaryWide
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

set_option maxHeartbeats 3000000 in
theorem rate_eq (C b K : ℝ) (x v : Species) (hv : tangent v) :
    Robust.rate metric (full (rates C b K) 0 x) v =
    cost C (K*x 0) (b*x 3) (K*x 6) (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) -
      234*(b*x 4)*v 3^2 := by
  have u : v 0+v 1+v 2+v 3+v 5+v 7 = 0 := congrFun hv.1 0
  have r : v 4+v 5+v 6+v 7 = 0 := congrFun hv.1 1
  have ez : v 1 = -(v 0)-v 2-v 3-v 5-v 7 := by linarith
  have er : v 4 = -(v 5)-v 6-v 7 := by linarith

  simp only [Robust.rate,reduce,← full_apply (rates C b K) 0 0 0,Binding.jac]
  simp [Binding.linear,Binding.A,Binding.T,Binding.Z,Binding.H,Binding.C,Binding.U,
    rates,ez,er,cost,smul_eq_mul,form]
  ring

theorem base_rate (C A D Y : ℝ) (v : Species) (hv : tangent v) :
    Robust.rate metric (base C A D Y) v =
    cost C A D Y (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) := by
  rw [base,rate_eq _ _ _ _ v hv]
  simp [state]

def linear (u w i j r s a t p c y h : ℝ) := u*a+w*t+i*p+j*c+r*y+s*h

theorem solve (C A D Y d u w i j r s : ℝ) (pd : 0 < d)
    (l : ∀ a t p c y h, cost C A D Y a t p c y h + d*form a t p c y h a t p c y h ≤
       (linear u w i j r s a t p c y h)^2)
    (g : ∀ a t p c y h, (linear u w i j r s a t p c y h)^2 +
       norm6 a t p c y h / 1000000 ≤ 2*d*form a t p c y h a t p c y h) :
    OneMode metric (base C A D Y) := by
  let L : Species := ![u,0,w,i,0,j,r,s]
  refine ⟨d,pd,line L,?_⟩
  intro v hv
  have e : line L v = linear u w i j r s (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) := by
    change L ⬝ᵥ v = _
    simp [L,dotProduct,Fin.sum_univ_succ,linear]
    ring
  rw [e,base_rate _ _ _ _ v hv,quad,reduce]
  exact ⟨l _ _ _ _ _ _,lt_of_lt_of_le (lt_add_of_pos_right _
    (div_pos (norm_pos _ hv) (by norm_num : (0:ℝ) < 1000000))) (g _ _ _ _ _ _)⟩

end Wide
end Rim
#print axioms Rim.Wide.solve
#print axioms Rim.Wide.rate_eq
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
