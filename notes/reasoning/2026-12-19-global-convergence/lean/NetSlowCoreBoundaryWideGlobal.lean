import NetSlowCoreBoundaryWideCore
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

variable {C b K : ℝ}

theorem level (C b K : ℝ) : Growth.Y (rates C b K) = C/K := by
  norm_num [Growth.Y,envzACRValue,rates]
  ring

theorem top (C b K E : ℝ) :
    ceilingY (rates C b K) E = C/K + (3/2+C/2)*E := by
  rw [ceilingY,level]
  norm_num [Cut.factor,ratio,β,rates]
  left
  ring

theorem wide_global (hc : C ∈ Icc 2 4) (pb : 0 < b) (pk : 0 < K)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (sup : m = 0 → C/K < R)
    (dose : K*E ≤ 2)
    (available : b*E ≤ 2 ∨ C/K + (3+C/2)*E ≤ R) :
    Cut.ClassGlobal (rates C b K) m E R := by
  have pc : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hc.1
  have hk : ∀ i, 0 < rates C b K i := by
    intro i
    fin_cases i <;> norm_num [rates,pb,pk,pc]
  have par : legal (rates C b K,m,E,R) := ⟨hk,hm,he,hr⟩
  have cap : K*ceilingY (rates C b K) E ≤ 11 := by
    rw [top,mul_add,mul_div_cancel₀ _ pk.ne']
    linarith only [hc.2,dose,mul_le_mul_of_nonneg_right hc.2 (mul_pos pk he).le]
  have bd : b*E ≤ 2 ∨ 1*E ≤ 2*(R-E-ceilingY (rates C b K) E) := by
    rw [top]
    exact available.imp_right fun h => by linarith only [h]
  have q := kinetic_box metric par definite one_pos (by norm_num [rates]) (by norm_num [rates])
    (by norm_num : (0:ℝ) < 2) bd (A := 2) (Y := 11) dose cap
    (fun _ ha hd hy h => box_planes hc hm ha hd hy h)
  exact q par (by rw [level]; exact sup)

end Wide
end Rim
#print axioms Rim.Wide.wide_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
