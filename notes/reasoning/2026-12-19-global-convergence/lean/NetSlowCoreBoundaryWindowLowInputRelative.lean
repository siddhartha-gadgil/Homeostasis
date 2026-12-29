import NetSlowCoreBoundaryWindowLowInputRescale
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

theorem input_units (hk : ∀ i, 0 < k i) (dp : 0 < d) :
    input (units k a d) = d*input k := by
  have h3 := hk 3
  have h4 := hk 4
  norm_num [input,units]
  rw [← mul_add]
  field_simp

theorem target_units (hk : ∀ i, 0 < k i) (ap : 0 < a) (dp : 0 < d) :
    Growth.Y (units k a d) = a*Growth.Y k := by
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  norm_num [Growth.Y,envzACRValue,units]
  rw [← mul_add d (k 3),← mul_add d (k 9)]
  field_simp

structure Relative (k : Nine.Rates) (E R r T : ℝ) : Prop where
  sensor : E/R ≤ T
  gap : Growth.Y k/R+r ≤ 1
  adp : k 0/k 7 ∈ Icc r T
  back : k 1/k 7 ∈ Icc r T
  offRate : k 6/k 7 ≤ T
  release : k 9/k 7 ∈ Icc r T
  hydro : k 10/k 7 ∈ Icc r T

theorem relative_supply {r T : ℝ} (rp : 0 < r) (lo : r ≤ 1) (hi : 1 ≤ T) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → 0 < E → 0 < R →
      Relative k E R r T → input k/k 7 ≤ q → input k/(k 5*R) ≤ q →
      ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨q,qp,h⟩ := sensor_uniform (T:=T) rp
  refine ⟨q,qp,?_⟩
  intro k E R hk he hr z low rel m hm
  have ap := inv_pos.mpr hr
  have hp := hk 7
  have dp := inv_pos.mpr hp
  apply global_units ap dp
  apply h _ _ _ (units_pos hk ap dp) _ (mul_pos ap he) _ _ _ _ (mul_nonneg dp.le hm)
  · rw [inv_mul_cancel₀ hr.ne']
    refine ⟨⟨le_rfl,lo.trans hi⟩,⟨lo,hi⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [target_units hk ap dp,inv_mul_eq_div]
      exact z.gap
    · simpa [units,inv_mul_eq_div] using z.adp
    · simpa [units,inv_mul_eq_div] using z.back
    · simpa [units,inv_mul_eq_div] using z.offRate
    · norm_num [units,hp.ne',lo,hi]
    · simpa [units,inv_mul_eq_div] using z.release
    simpa [units,inv_mul_eq_div] using z.hydro
  · rw [inv_mul_eq_div]
    exact z.sensor
  · rw [input_units hk dp,inv_mul_eq_div]
    exact low
  · rw [input_units hk dp]
    norm_num [units]
    field_simp
    linarith only [(div_le_iff₀ (mul_pos (hk 5) hr)).mp rel]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.relative_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
