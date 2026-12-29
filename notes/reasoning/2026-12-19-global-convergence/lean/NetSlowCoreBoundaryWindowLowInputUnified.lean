import NetSlowCoreBoundaryWindowLowInputCeiling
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

theorem supply_cutoff (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) {Y : ℝ} (hy : Y < R) :
    ∃ q > 0, ∀ C D F K, 0 < C → 0 < D → 0 < F → 0 < K →
      C*F/(D+F) ≤ q → Growth.Y (branch k C D F K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨L,lp,b,bp,w⟩ := weak_removal hk he hr hy
  obtain ⟨ρ,rp,a,pa,h⟩ := branch_cutoff hk he hy
  obtain ⟨T,tp,s,sp,j⟩ := narrow_cutoff hk he hr
  have mp := mul_pos (hk 8) (multiplier_pos hk)
  refine ⟨min (min b a) (min (s*ρ) (L*T/(k 8*multiplier k))),
    lt_min (lt_min bp pa) (lt_min (mul_pos sp rp) (div_pos (mul_pos lp tp) mp)),?_⟩
  intro C D F K cp dp fp kp bd y
  obtain ⟨ba,st⟩ := le_min_iff.mp bd
  obtain ⟨qb,qa⟩ := le_min_iff.mp ba
  obtain ⟨qs,qt⟩ := le_min_iff.mp st
  rcases le_or_gt K L with small|large
  · exact w C D F K cp dp fp kp small qb y
  by_cases sel : min C F/(D+F) ≤ ρ
  · exact h C D F K cp dp fp kp qa sel y
  have cs : C ≤ s := by
    have den := add_pos dp fp
    have lt := (lt_div_iff₀ den).mp (lt_of_not_ge sel)
    apply le_of_mul_le_mul_right _ fp
    linarith only [(div_le_iff₀ den).mp qs,
      mul_le_mul_of_nonneg_left (lt.trans_le (min_le_right C F)).le sp.le]
  apply j C D F K cp dp fp kp cs
  have e : Growth.Y (branch k C D F K)*K = C*F/(D+F)*(k 8*multiplier k) := by
    have h1 := hk 1
    have h8 := hk 8
    have h10 := hk 10
    norm_num [Growth.Y,envzACRValue,branch,vary,replaceRates,Mobile.capture,Function.update,multiplier]
    field_simp
  apply le_of_mul_le_mul_right _ kp
  linarith only [e,(le_div_iff₀ mp).mp qt,mul_lt_mul_of_pos_right large tp]

theorem low_supply (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    ∃ q > 0, ∀ C D F, 0 < C → 0 < D → 0 < F →
      C*F/(D+F) ≤ q → ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F (k 8)) m E R := by
  obtain ⟨a,pa,l⟩ := supply_cutoff hk he hr (show R/2 < R by linarith)
  have h := multiplier_pos hk
  refine ⟨min a (R/2/multiplier k),lt_min pa (div_pos (half_pos hr) h),?_⟩
  intro C D F cp dp fp bd
  obtain ⟨le,x⟩ := le_min_iff.mp bd
  apply l C D F _ cp dp fp (hk 8) le
  have e : Growth.Y (branch k C D F (k 8)) = C*F/(D+F)*multiplier k := by
    norm_num [Growth.Y,envzACRValue,branch,vary,replaceRates,Mobile.capture,Function.update,multiplier]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e]
  exact (le_div_iff₀ h).mp x

theorem prescribed_positive (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) {y₁ : ℝ}
    (hi : y₁ < R) :
    ∃ q > 0, ∀ C D F, 0 < C → 0 < D → 0 < F →
      C*F/(D+F) ≤ q → ∀ y ∈ Ioc 0 y₁,
      let K := k 8*(C*F/(D+F)*multiplier k)/y
      0 < K ∧ Growth.Y (branch k C D F K) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨a,pa,h⟩ := supply_cutoff hk he hr hi
  have p := multiplier_pos hk
  refine ⟨a,pa,?_⟩
  intro C D F cp dp fp le y hy K
  have py := hy.1
  have b := div_pos (mul_pos cp fp) (add_pos dp fp)
  have kp : 0 < K := div_pos (mul_pos (hk 8) (mul_pos b p)) py
  have eq : Growth.Y (branch k C D F K) = y := by
    have h0 := hk 0
    have h1 := hk 1
    have h8 := hk 8
    have h9 := hk 9
    have h10 := hk 10
    norm_num [Growth.Y,envzACRValue,branch,vary,replaceRates,Mobile.capture,Function.update,K,multiplier]
    field_simp
  exact ⟨kp,eq,h C D F K cp dp fp kp le (eq.le.trans hy.2)⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.supply_cutoff
#print axioms Rim.Window.LowInput.prescribed_positive
#print axioms Rim.Window.LowInput.low_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
