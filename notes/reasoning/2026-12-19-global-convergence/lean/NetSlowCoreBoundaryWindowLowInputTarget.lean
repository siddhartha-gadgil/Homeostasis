import NetSlowCoreBoundaryWindowLowInputLimit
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

theorem cutoff (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∀ K, 0 < K → K ≤ k 8 →
      Growth.Y (replaceRates k c K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (replaceRates k c K) m E R := by
  obtain ⟨a,pa,le⟩ := Metric.eventually_nhds_iff.mp (parameter_limit hk he hy)
  refine ⟨a/2,half_pos pa,?_⟩
  intro c cp ca
  refine le ?_ cp
  rw [Real.dist_eq,sub_zero,abs_of_pos cp]
  linarith

theorem proportional (k : Nine.Rates) (c : ℝ) :
    Growth.Y (Mobile.capture k c)*k 2 = c*Growth.Y k := by
  norm_num [Growth.Y,envzACRValue,Mobile.capture,Function.update]
  ring

theorem slow_capture (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (Mobile.capture k c) m E R := by
  obtain ⟨a,pa,h⟩ := cutoff hk he (show R/2 < R by linarith)
  have yp := Growth.Y_pos hk
  refine ⟨min a (R/2*k 2/Growth.Y k),lt_min pa (div_pos (mul_pos (half_pos hr) (hk 2)) yp),?_⟩
  intro c cp le
  obtain ⟨ca,cy⟩ := le_min_iff.mp le
  have bd : Growth.Y (Mobile.capture k c) ≤ R/2 := by
    apply le_of_mul_le_mul_right _ (hk 2)
    rw [proportional]
    exact (le_div_iff₀ yp).mp cy
  have eq : replaceRates k c (k 8) = Mobile.capture k c := by
    unfold replaceRates
    have x : k 8 = Mobile.capture k c 8 := by norm_num [Mobile.capture,Function.update]
    rw [x,Function.update_eq_self]
  have f := h c cp ca _ (hk 8) le_rfl
  rw [eq] at f
  exact f bd

theorem prescribed (hk : ∀ i, 0 < k i) (he : 0 < E) {y₀ y₁ : ℝ}
    (lo : 0 < y₀) (hi : y₁ < R) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∀ y ∈ Icc y₀ y₁,
      Growth.Y (Mobile.tune (Mobile.capture k c) y) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (Mobile.tune (Mobile.capture k c) y) m E R := by
  obtain ⟨a,pa,h⟩ := cutoff hk he hi
  have yp := Growth.Y_pos hk
  refine ⟨min a (y₀*k 2/Growth.Y k),lt_min pa (div_pos (mul_pos lo (hk 2)) yp),?_⟩
  intro c cp le y hy
  obtain ⟨ca,cy⟩ := le_min_iff.mp le
  have yb : Growth.Y (Mobile.capture k c) ≤ y := by
    apply le_trans _ hy.1
    apply le_of_mul_le_mul_right _ (hk 2)
    rw [proportional]
    exact (le_div_iff₀ yp).mp cy
  have py := lo.trans_le hy.1
  have hc := Mobile.capture_pos hk cp
  have eq := Mobile.tune_target hc py
  refine ⟨eq,?_⟩
  apply h c cp ca _ (div_pos (mul_pos (hc 8) (Growth.Y_pos hc)) py) _ (eq.le.trans hy.2)
  apply (div_le_iff₀ py).mpr
  have z : Mobile.capture k c 8 = k 8 := by norm_num [Mobile.capture,Function.update]
  rw [z]
  exact mul_le_mul_of_nonneg_left yb (hk 8).le

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.cutoff
#print axioms Rim.Window.LowInput.slow_capture
#print axioms Rim.Window.LowInput.prescribed
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
