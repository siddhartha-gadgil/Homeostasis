import NetSlowCoreBoundarySample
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
namespace Sample

set_option maxHeartbeats 1800000 in
theorem upper (a t p c y h : ℝ) :
    (ell a t p c y h / 10)^2 + (a^2+t^2+p^2+c^2+y^2+h^2)/10000 ≤
    2*(2/5)*form a t p c y h a t p c y h := by
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/29759900*1*((297599)*a+(94400)*t+(226800)*p+(226800)*c+(-12400)*y+(132000)*h)^2 +
      1/3149862715746079900*1*((105842516801)*t+(11087890800)*p+(11087890800)*c+(4860787600)*y+(10156724000)*h)^2 +
      1/5301906660228838130049700*3*((66622904209301)*p+(62378858028100)*c+(18844471416700)*y+(24093789005000)*h)^2 +
      1/6648517645741871407475917533329900*1*((997932726687362599)*c+(301492698195783300)*y+(385476530290995000)*h)^2 +
      1/2314212022552920616390602235027303590405993900*1*((1220529495713206600495719)*y+(710909292612816832841000)*h)^2 +
      1/122052949571320660049571900*165082126801105197098561130281*((1)*h)^2)/100 by positivity) using 1
  unfold ell form
  ring

theorem strict (v : Species) (hv : tangent v) :
    (line v)^2 < 2*(2/5)*quad metric v := by
  have s : v 0+v 1+v 2+v 3+v 5+v 7 = 0 := congrFun hv.1 0
  have r : v 4+v 5+v 6+v 7 = 0 := congrFun hv.1 1
  have pos : 0 < (v 0^2+v 2^2+v 3^2+v 5^2+v 6^2+v 7^2)/10000 := by
    by_contra! l
    have e0 : v 0 = 0 := by nlinarith only [l,sq_nonneg (v 0),sq_nonneg (v 2),sq_nonneg (v 3),sq_nonneg (v 5),sq_nonneg (v 6),sq_nonneg (v 7)]
    have e2 : v 2 = 0 := by nlinarith only [l,sq_nonneg (v 0),sq_nonneg (v 2),sq_nonneg (v 3),sq_nonneg (v 5),sq_nonneg (v 6),sq_nonneg (v 7)]
    have e3 : v 3 = 0 := by nlinarith only [l,sq_nonneg (v 0),sq_nonneg (v 2),sq_nonneg (v 3),sq_nonneg (v 5),sq_nonneg (v 6),sq_nonneg (v 7)]
    have e5 : v 5 = 0 := by nlinarith only [l,sq_nonneg (v 0),sq_nonneg (v 2),sq_nonneg (v 3),sq_nonneg (v 5),sq_nonneg (v 6),sq_nonneg (v 7)]
    have e6 : v 6 = 0 := by nlinarith only [l,sq_nonneg (v 0),sq_nonneg (v 2),sq_nonneg (v 3),sq_nonneg (v 5),sq_nonneg (v 6),sq_nonneg (v 7)]
    have e7 : v 7 = 0 := by nlinarith only [l,sq_nonneg (v 0),sq_nonneg (v 2),sq_nonneg (v 3),sq_nonneg (v 5),sq_nonneg (v 6),sq_nonneg (v 7)]
    apply hv.2
    ext i
    fin_cases i <;> simp <;> linarith
  rw [line_eq,quad,reduce]
  exact lt_of_lt_of_le (lt_add_of_pos_right _ pos) (upper _ _ _ _ _ _)

theorem definite : coercive metric := by
  intro v hv
  linarith only [strict v hv,sq_nonneg (line v)]

end Sample
end Rim
#print axioms Rim.Sample.definite
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
