import NetSlowCoreBoundarySampleUpper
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

def rates : Nine.Rates := ![1,1,1,1,1,100,1,1,1,1,1]

def cost (A D s Y a t p c y h : ℝ) :=
  let z := -a-t-p-c-h
  let g := 100*((s-Y)*p+D*(-c-y-h))
  let w := Y*a+A*y
  form (z-a+2*h-w) (z-2*t) (t-g+c) (g-2*c) (h+c-w) (w-2*h) a t p c y h +
  form a t p c y h (z-a+2*h-w) (z-2*t) (t-g+c) (g-2*c) (h+c-w) (w-2*h) +
  2/5*form a t p c y h a t p c y h

def check (A D s Y : ℝ) := ∀ a t p c y h,
  cost A D s Y a t p c y h ≤ (ell a t p c y h/10)^2

set_option maxHeartbeats 2400000 in
theorem cost_eq (A D i Y : ℝ) (v : Species) (hv : tangent v) :
    Robust.rate metric (full rates 0 (strip (A,D) 8 i Y)) v + 2/5*quad metric v =
    cost A D (8-i) Y (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) := by
  have u : v 0+v 1+v 2+v 3+v 5+v 7 = 0 := congrFun hv.1 0
  have r : v 4+v 5+v 6+v 7 = 0 := congrFun hv.1 1
  have ez : v 1 = -(v 0)-v 2-v 3-v 5-v 7 := by linarith
  have er : v 4 = -(v 5)-v 6-v 7 := by linarith
  simp only [Robust.rate,quad,reduce,← full_apply rates 0 0 0,Binding.jac]
  simp [Binding.linear,Binding.A,Binding.T,Binding.Z,Binding.H,Binding.C,Binding.U,
    rates,strip,donor,substrate,ez,er,cost,smul_eq_mul]
  congr 2 <;> ring

theorem pass (A D i Y : ℝ) (h : check A D (8-i) Y) :
    OneMode metric (full rates 0 (strip (A,D) 8 i Y)) := by
  refine ⟨2/5,by norm_num,line,fun v hv => ⟨?_,strict v hv⟩⟩
  rw [cost_eq A D i Y v hv,line_eq]
  exact h _ _ _ _ _ _

end Sample
end Rim
#print axioms Rim.Sample.pass
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
