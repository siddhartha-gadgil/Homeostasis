import NetSlowCoreBoundaryWindowPeak
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

def rows (k : Nine.Rates) (m g h a y : ℝ) (w : Six) : Six := ![
  k 6*(w 1-w 0)+h*(w 2-w 0)-(g+m)*w 0-k 4*w 5,
  k 7*(w 0-w 1)-m*w 1-k 4*w 5,
  k 10*(w 3-w 2)-m*w 2-k 4*w 5,
  a*(w 1-w 3)+(k 9+y)*(w 2-w 3)+y*w 4-m*w 3-k 4*w 5,
  k 1*(w 1-w 4-w 5)+k 0*(w 3-w 2-w 4)-m*w 4,
  k 2*(w 1-w 4-w 5)-(k 3+k 4+m)*w 5]

def cost (k : Nine.Rates) (m g h a y : ℝ) (w : Six) : Six := ![
  k 6*(w 1-w 0)+h*(w 2-w 0)-(g+m)*w 0+k 4*w 5,
  k 7*(w 0-w 1)-m*w 1+k 4*w 5,
  k 10*(w 3-w 2)-m*w 2+k 4*w 5,
  a*(w 1-w 3)+(k 9+y)*(w 2-w 3)+y*w 4-m*w 3+k 4*w 5,
  k 1*(w 1-w 4+w 5)+k 0*(w 3+w 2-w 4)-m*w 4,
  k 2*(w 1+w 4-w 5)-(k 3+k 4+m)*w 5]

def split (k : Nine.Rates) (u v : Species) (g h a y : ℝ) :=
  k 5*(u 3*u 4-v 3*v 4) = g*(u 3-v 3)+h*(u 4-v 4) ∧
  k 8*(u 0*u 6-v 0*v 6) = a*(u 6-v 6)+y*(u 0-v 0)

set_option maxHeartbeats 2400000 in
theorem dynamics (tu : envzCons u = ![E,R]) (tv : envzCons v = ![E,R])
    {g h a y : ℝ} (sp : split k u v g h a y) (m : ℝ) :
    coord (velocity k m E R u - velocity k m E R v) =
    rows k m g h a y (coord (u-v)) := by
  have e := congrFun tu 0
  have f := congrFun tv 0
  have b := congrFun tu 1
  have c := congrFun tv 1
  simp [envzCons] at e f b c
  ext i
  fin_cases i <;> simp [coord,velocity,envz_field,rows]
  · linear_combination sp.1
  · ring
  · ring
  · linear_combination sp.2 + a*(b-c)
  · linear_combination k 1*(e-f)
  · linear_combination k 2*(e-f)

end Window
end Rim
#print axioms Rim.Window.dynamics
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
