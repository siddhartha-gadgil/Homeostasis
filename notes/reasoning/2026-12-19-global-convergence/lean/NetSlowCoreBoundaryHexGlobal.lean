import NetSlowCoreBoundaryHexDerivative
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
namespace Hex

open Wide

variable {C b K : ℝ}

theorem transfer_free (hc : C ∈ Icc 2 4) (pb : 0 < b) (pk : 0 < K)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (sup : m = 0 → C/K < R)
    (dose : K*E ≤ 2) :
    Cut.ClassGlobal (rates C b K) m E R := by
  have pc : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hc.1
  have hk : ∀ i, 0 < rates C b K i := by
    intro i
    fin_cases i <;> norm_num [rates,pb,pk,pc]
  have par : legal (rates C b K,m,E,R) := ⟨hk,hm,he,hr⟩
  have cap : K*ceilingY (rates C b K) E ≤ 11 := by
    rw [top,mul_add,mul_div_cancel₀ _ pk.ne']
    linarith only [hc.2,dose,mul_le_mul_of_nonneg_right hc.2 (mul_pos pk he).le]
  have q := Envelope.transfer_global par weights reset_p reset_r (by
    intro a y ha hy
    apply Envelope.rectangle (A := 2) (Y := 11) (by norm_num) (by norm_num)
      (fun _ h _ g => contract b K hc h g)
    · exact ⟨ha.1,ha.2.trans dose⟩
    · exact ⟨hy.1,hy.2.trans cap⟩)
  exact q par (by rw [level]; exact sup)

end Hex
end Rim
#print axioms Rim.Hex.transfer_free
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
