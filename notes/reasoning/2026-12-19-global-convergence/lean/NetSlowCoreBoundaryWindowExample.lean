import NetSlowCoreBoundaryWindowReference
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

open Expansion
variable {v : Species}

def weights : Six := ![34,37,200,197,104,48]

theorem example_cost (hm : 0 ≤ m) (hr : R ≤ 25) (r : 22 ≤ v 4) (a : 18 ≤ v 0+m)
    (i : Fin 6) : cost rates m (rates 5*v 4) (rates 5*4) (rates 8*v 0)
      (rates 8*R) weights i < 0 := by
  fin_cases i <;> norm_num [cost,rates,weights] <;> linarith

theorem expanding_global (hm : 0 ≤ m) (he : E ∈ Icc 23 24) (hr : R ∈ Icc 24 25) :
    Cut.ClassGlobal rates m E R := by
  have hk := Expansion.positive.1
  have pe : 0 < E := by linarith [he.1]
  have pr : 0 < R := by linarith [hr.1]
  have hy : m = 0 → Growth.Y rates < R := by
    intro _
    norm_num [Growth.Y,envzACRValue,rates]
    linarith [hr.1]
  obtain ⟨u,hp,tv⟩ := steady hk hm pe pr hy
  have b := reserve_eq hm he hr tv hp
  apply six_tests (d := 1/40) (L := 1) (P := 4) (w := weights) hk pe pr hm hy tv hp
  · norm_num
  · norm_num [β,rates]
  · norm_num
  · norm_num [β,Growth.Y,envzACRValue,rates]
  · norm_num
  · norm_num [τ,rates]
  · norm_num [ratio,rates]
    linarith [he.2,hr.1]
  · intro i; fin_cases i <;> norm_num [weights]
  · norm_num [weights]
  · norm_num [weights]
  · exact example_cost hm hr.2 b.1 b.2

theorem instance_global (hm : 0 ≤ m) :
    Cut.ClassGlobal rates m (envzCons state 0) (envzCons state 1) := by
  apply expanding_global hm <;> norm_num [envzCons,state,Expansion.r,l]

end Window
end Rim
#print axioms Rim.Window.instance_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
