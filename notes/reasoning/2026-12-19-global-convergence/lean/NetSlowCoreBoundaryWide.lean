import NetSlowCoreBoundarySampleGlobal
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

def metric : Robust.Form := Matrix.of ![
  ![1000,0,248,163,0,163,-110,615],
  ![0,0,0,0,0,0,0,0],
  ![248,0,504,419,0,419,50,231],
  ![163,0,419,581,0,464,127,215],
  ![0,0,0,0,0,0,0,0],
  ![163,0,419,464,0,464,127,215],
  ![-110,0,50,127,0,127,142,3],
  ![615,0,231,215,0,215,3,656]]

def form (a t p c y h A T D C Y H : ℝ) :=
  a * ((1000)*A+(248)*T+(163)*D+(163)*C+(-110)*Y+(615)*H) +
  t * ((248)*A+(504)*T+(419)*D+(419)*C+(50)*Y+(231)*H) +
  p * ((163)*A+(419)*T+(581)*D+(464)*C+(127)*Y+(215)*H) +
  c * ((163)*A+(419)*T+(464)*D+(464)*C+(127)*Y+(215)*H) +
  y * ((-110)*A+(50)*T+(127)*D+(127)*C+(142)*Y+(3)*H) +
  h * ((615)*A+(231)*T+(215)*D+(215)*C+(3)*Y+(656)*H)

theorem reduce (u v : Species) : u ⬝ᵥ (metric *ᵥ v) =
    form (u 0) (u 2) (u 3) (u 5) (u 6) (u 7) (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) := by
  simp [metric,form,mulVec,dotProduct,Fin.sum_univ_succ]
  ring


def line (l : Species) : Species →ₗ[ℝ] ℝ where
  toFun v := l ⬝ᵥ v
  map_add' := by intro v w; rw [dotProduct_add]
  map_smul' := by intro r v; simp [dotProduct_smul]

def norm6 (a t p c y h : ℝ) := a^2+t^2+p^2+c^2+y^2+h^2

theorem norm_pos (v : Species) (hv : tangent v) :
    0 < norm6 (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) := by
  have s : v 0+v 1+v 2+v 3+v 5+v 7 = 0 := congrFun hv.1 0
  have r : v 4+v 5+v 6+v 7 = 0 := congrFun hv.1 1
  have pos : 0 < (v 0^2+v 2^2+v 3^2+v 5^2+v 6^2+v 7^2) := by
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

  exact pos

def rates (C b K : ℝ) : Nine.Rates := ![1,1,C,1,1,b,1,1,K,1,1]
def state (A D G Y : ℝ) : Species := ![A,0,0,D,G,0,Y,0]
def base (C A D Y : ℝ) := full (rates C 1 1) 0 (state A D 0 Y)

def cost (B A D Y a t p c y h : ℝ) :=
  let z := -a-t-p-c-h
  let g := D*(-c-y-h)
  let w := Y*a+A*y
  form (z-a+2*h-w) (B*z-2*t) (t-g+c) (g-2*c) (h+c-w) (w-2*h) a t p c y h +
  form a t p c y h (z-a+2*h-w) (B*z-2*t) (t-g+c) (g-2*c) (h+c-w) (w-2*h)

end Wide
end Rim
#print axioms Rim.Wide.norm_pos
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
