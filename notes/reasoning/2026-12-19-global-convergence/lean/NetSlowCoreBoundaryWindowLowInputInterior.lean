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
  have tp : 0 < T := by linarith
  let L := T/r*((T+T)/r)*(T/r)
  have lp : 0 < L := by unfold L; positivity
  refine ⟨min a (a/L),lt_min ap (div_pos ap lp),?_⟩
  intro k E R hk he hr z low sensor y
  obtain ⟨la,lb⟩ := le_min_iff.mp low
  apply h k E R hk he hr z la
  right
  refine ⟨sensor.trans (min_le_left _ _),?_⟩
  rw [binding_ratio hk hr]
  have p : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have b := hk 1
  have c := hk 7
  have d := hk 10
  have n := hk 9
  have yy := Growth.Y_pos hk
  calc
    _ ≤ input k/k 7 * T / r * ((T+T)/r) * (T/r) := by
      gcongr
      · exact z.adp.2
      · exact z.back.1
      · exact z.release.2
      · exact z.hydro.2
      · exact z.hydro.1
      exact z.sensor
    _ = input k/k 7*L := by unfold L; ring
    _ ≤ a := (le_div_iff₀ lp).mp lb

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.interior_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
