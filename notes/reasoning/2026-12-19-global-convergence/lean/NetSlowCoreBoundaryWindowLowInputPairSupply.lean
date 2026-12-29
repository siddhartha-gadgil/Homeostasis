import NetSlowCoreBoundaryWindowLowInputBox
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

variable {r T : ℝ}

def occupancyTest (k : Nine.Rates) := min (k 2) (k 4)/(k 3+k 4)

theorem box_supply (rp : 0 < r) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → RangeData k r R r T →
      0 < E → E ≤ T → input k ≤ q →
      (input k ≤ q*k 5 ∨ E ≤ q ∨ (r ≤ Growth.Y k ∧ occupancyTest k ≤ q)) →
      ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨a,ap,h⟩ := mixed_supply (T:=T) rp
  obtain ⟨σ,η,b,c⟩ := box_cut (lt_min rp ap) T
  refine ⟨min a (min b (a*b)),lt_min ap (lt_min c.qp (mul_pos ap c.qp)),?_⟩
  intro k E R hk z he et low sel m hm
  obtain ⟨la,lb⟩ := le_min_iff.mp low
  have fast := h k E R hk z he et la
  rcases sel with s|e|⟨y,t⟩
  · exact fast (Or.inl (s.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hk 5).le))) m hm
  · exact fast (Or.inr (e.trans (min_le_left _ _))) m hm
  rcases le_total E a with scarce|large
  · exact fast (Or.inr scarce) m hm
  rcases le_total (k 5) b with small|big
  · have l := (min_le_right a (min b (a*b))).trans (min_le_left _ _)
    have w := range_weaken z (min_le_left r a) ((min_le_right _ _).trans large) et
    exact box_window hk (lt_min rp ap) w c ((min_le_left _ _).trans y) (le_min_iff.mp lb).1
      small (t.trans l) hm
  exact fast (Or.inl ((le_min_iff.mp lb).2.trans (mul_le_mul_of_nonneg_left big ap.le))) m hm

theorem test_units (hk : ∀ i, 0 < k i) (dp : 0 < d) :
    occupancyTest (units k a d) = occupancyTest k := by
  have h3 := hk 3
  have h4 := hk 4
  norm_num [occupancyTest,units]
  rw [← mul_min_of_nonneg _ _ dp.le,← mul_add]
  field_simp

theorem pair_supply {r T : ℝ} (rp : 0 < r) (lo : r ≤ 1) (hi : 1 ≤ T) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → 0 < E → 0 < R →
      Relative k E R r T → input k/k 7 ≤ q → (input k/(k 5*R) ≤ q ∨
        E/R ≤ q ∨ (r ≤ Growth.Y k/R ∧ occupancyTest k ≤ q)) →
      ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨q,qp,h⟩ := box_supply (T:=T) rp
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
    rcases rel with rel|e|⟨y,t⟩
    · left
      norm_num [units]
      field_simp
      linarith only [(div_le_iff₀ (mul_pos (hk 5) hr)).mp rel]
    · right; left; rwa [inv_mul_eq_div]
    right; right
    rwa [target_units hk ap dp,inv_mul_eq_div,test_units hk dp, and_iff_right y]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.pair_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
