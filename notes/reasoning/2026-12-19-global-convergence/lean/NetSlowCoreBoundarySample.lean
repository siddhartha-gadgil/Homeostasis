import NetSlowCoreBoundaryGramShift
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

def metric : Robust.Form := Matrix.of ![
  ![47,0,2,7,0,7,-25,13],
  ![0,0,0,0,0,0,0,0],
  ![2,0,58,35,0,35,25,13],
  ![7,0,35,100,0,98,59,32],
  ![0,0,0,0,0,0,0,0],
  ![7,0,35,98,0,98,59,32],
  ![-25,0,25,59,0,59,67,16],
  ![13,0,13,32,0,32,16,33]]

def form (a t p c y h A T D C Y H : ℝ) :=
  a * ((47)*A+(2)*T+(7)*D+(7)*C+(-25)*Y+(13)*H) +
  t * ((2)*A+(58)*T+(35)*D+(35)*C+(25)*Y+(13)*H) +
  p * ((7)*A+(35)*T+(100)*D+(98)*C+(59)*Y+(32)*H) +
  c * ((7)*A+(35)*T+(98)*D+(98)*C+(59)*Y+(32)*H) +
  y * ((-25)*A+(25)*T+(59)*D+(59)*C+(67)*Y+(16)*H) +
  h * ((13)*A+(13)*T+(32)*D+(32)*C+(16)*Y+(33)*H)

theorem reduce (u v : Species) : u ⬝ᵥ (metric *ᵥ v) =
    form (u 0) (u 2) (u 3) (u 5) (u 6) (u 7) (v 0) (v 2) (v 3) (v 5) (v 6) (v 7) := by
  simp [metric,form,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

def loadVec : Species := ![28,0,-28,-61,0,-61,-67,-10]

def line : Species →ₗ[ℝ] ℝ where
  toFun v := (loadVec ⬝ᵥ v)/10
  map_add' := by intro v w; rw [dotProduct_add,add_div]
  map_smul' := by intro r v; simp [dotProduct_smul]; ring

def ell (a t p c y h : ℝ) := 28*a-28*t-61*p-61*c-67*y-10*h

theorem line_eq (v : Species) : line v = ell (v 0) (v 2) (v 3) (v 5) (v 6) (v 7)/10 := by
  change (loadVec ⬝ᵥ v)/10 = _
  simp [loadVec,dotProduct,Fin.sum_univ_succ,ell]
  ring

end Sample
end Rim
#print axioms Rim.Sample.reduce
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
