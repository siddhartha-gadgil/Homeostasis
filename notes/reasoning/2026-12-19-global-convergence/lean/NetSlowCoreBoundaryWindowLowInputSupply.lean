import NetSlowCoreBoundaryWindowLowInputConditions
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

theorem weak_removal (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) {Y : ℝ} (hy : Y < R) :
    ∃ L > 0, ∃ q > 0, ∀ C D F K, 0 < C → 0 < D → 0 < F → 0 < K → K ≤ L →
      C*F/(D+F) ≤ q → Growth.Y (branch k C D F K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨ρ,rp,a,pa,h⟩ := branch_cutoff hk he hy
  obtain ⟨s,sp,j⟩ := joint_cutoff hk he hr hy
  refine ⟨min (k 8) s,lt_min (hk 8) sp,min a (s*ρ),lt_min pa (mul_pos sp rp),?_⟩
  intro C D F K cp dp fp kp kb bd
  obtain ⟨ka,ks⟩ := le_min_iff.mp kb
  obtain ⟨qa,qs⟩ := le_min_iff.mp bd
  by_cases sel : min C F/(D+F) ≤ ρ
  · exact h C D F K cp dp fp kp ka qa sel
  apply j C D F K cp dp fp kp _ ks
  have den := add_pos dp fp
  have lt := (lt_div_iff₀ den).mp (lt_of_not_ge sel)
  apply le_of_mul_le_mul_right _ fp
  linarith only [(div_le_iff₀ den).mp qs,
    mul_le_mul_of_nonneg_left (lt.trans_le (min_le_right C F)).le sp.le]

theorem prescribed_supply (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) {y₀ y₁ : ℝ}
    (lo : 0 < y₀) (hi : y₁ < R) :
    ∃ q > 0, ∀ C D F, 0 < C → 0 < D → 0 < F →
      C*F/(D+F) ≤ q → ∀ y ∈ Icc y₀ y₁,
      let K := k 8*(C*F/(D+F)*multiplier k)/y
      0 < K ∧ Growth.Y (branch k C D F K) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨ρ,rp,a,pa,h⟩ := weak_removal hk he hr hi
  have p := multiplier_pos hk
  have mp := mul_pos (hk 8) p
  refine ⟨min a (ρ*y₀/(k 8*multiplier k)),lt_min pa (div_pos (mul_pos rp lo) mp),?_⟩
  intro C D F cp dp fp le y hy K
  obtain ⟨ca,cy⟩ := le_min_iff.mp le
  have py := lo.trans_le hy.1
  have b := div_pos (mul_pos cp fp) (add_pos dp fp)
  have kp : 0 < K := div_pos (mul_pos (hk 8) (mul_pos b p)) py
  have kb : K ≤ ρ := by
    apply (div_le_iff₀ py).mpr
    linarith only [(le_div_iff₀ mp).mp cy,mul_le_mul_of_nonneg_left hy.1 rp.le]
  have eq : Growth.Y (branch k C D F K) = y := by
    have h0 := hk 0
    have h1 := hk 1
    have h8 := hk 8
    have h9 := hk 9
    have h10 := hk 10
    norm_num [Growth.Y,envzACRValue,branch,vary,replaceRates,Mobile.capture,Function.update,K,multiplier]
    field_simp
  exact ⟨kp,eq,h C D F K cp dp fp kp kb ca (eq.le.trans hy.2)⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.prescribed_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
