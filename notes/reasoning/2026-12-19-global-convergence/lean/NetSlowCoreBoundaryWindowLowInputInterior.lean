import NetSlowCoreBoundaryWindowLowInputMixed
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

theorem binding_ratio (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    k 8*E/k 7 = input k/k 7 * (k 0/k 7) / (k 1/k 7) *
      ((k 9/k 7+k 10/k 7)/(k 10/k 7)) * ((E/R)/(Growth.Y k/R)) := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  unfold input Growth.Y envzACRValue
  rw [← add_div]
  field_simp

theorem interior_supply {r T : ℝ} (rp : 0 < r) (lo : r ≤ 1) (hi : 1 ≤ T) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → 0 < E → 0 < R →
      Relative k E R r T → input k/k 7 ≤ q → E/R ≤ q → r ≤ Growth.Y k/R →
      ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨a,ap,h⟩ := rare_supply rp lo hi
  exact ⟨a,ap,fun k E R hk he hr z l e _ => h k E R hk he hr z l (Or.inr e)⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.interior_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
