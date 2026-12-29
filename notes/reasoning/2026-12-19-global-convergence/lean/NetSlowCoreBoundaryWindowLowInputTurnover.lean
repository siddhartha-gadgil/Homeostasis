import NetSlowCoreBoundaryWindowLowInputPairSupply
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

theorem turnover_test (hk : ∀ i, 0 < k i) {q r : ℝ} (qp : 0 < q)
    (speed : r ≤ (k 3+k 4)/k 7) (low : input k/k 7 ≤ q^2*r) :
    occupancyTest k ≤ q := by
  have p := add_pos (hk 3) (hk 4)
  have small := (le_div_iff₀ (hk 7)).mp speed
  have u := (div_le_iff₀ (hk 7)).mp low
  have b := (div_le_iff₀ p).mp u
  have t := lt_min (hk 2) (hk 4)
  unfold occupancyTest
  rw [div_le_iff₀ p]
  apply le_of_sq_le_sq _ (mul_pos qp p).le
  linarith only [mul_le_mul (min_le_left (k 2) (k 4)) (min_le_right (k 2) (k 4)) t.le (hk 2).le,
    b,mul_le_mul_of_nonneg_left small (mul_pos (sq_pos_of_pos qp) p).le]

theorem turnover_supply {r T : ℝ} (rp : 0 < r) (lo : r ≤ 1) (hi : 1 ≤ T) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → 0 < E → 0 < R →
      Relative k E R r T → r ≤ Growth.Y k/R → r ≤ (k 3+k 4)/k 7 →
      input k/k 7 ≤ q → ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨a,ap,h⟩ := pair_supply rp lo hi
  refine ⟨min a (a^2*r),lt_min ap (mul_pos (sq_pos_of_pos ap) rp),?_⟩
  intro k E R hk he hr z y speed low
  obtain ⟨l,t⟩ := le_min_iff.mp low
  exact h k E R hk he hr z l (Or.inr (Or.inr ⟨y,turnover_test hk ap speed t⟩))

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.turnover_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
