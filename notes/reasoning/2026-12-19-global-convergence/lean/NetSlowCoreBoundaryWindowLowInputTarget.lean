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

theorem ratio_cutoff (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∃ ρ > 0, ∀ C D K, 0 < C → 0 < D → 0 < K → K ≤ k 8 → C/(D+k 4) ≤ ρ →
      Growth.Y (vary k C D K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (vary k C D K) m E R := by
  obtain ⟨a,pa,le⟩ := Metric.eventually_nhds_iff.mp (ratio_limit hk he hy)
  refine ⟨a/2,half_pos pa,?_⟩
  intro C D K cp dp kp kb l
  have j : dist (C/(D+k 4)) 0 < a := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos cp (add_pos dp (hk 4)))]
    linarith
  exact le j C D K cp dp kp kb rfl

def factor (k : Nine.Rates) := k 0*k 4*(k 9+k 10)/(k 1*k 8*k 10)

theorem factor_pos (hk : ∀ i, 0 < k i) : 0 < factor k :=
  div_pos (mul_pos (mul_pos (hk 0) (hk 4)) (add_pos (hk 9) (hk 10)))
    (mul_pos (mul_pos (hk 1) (hk 8)) (hk 10))

theorem linear (k : Nine.Rates) (C D : ℝ) :
    Growth.Y (vary k C D (k 8)) = C/(D+k 4)*factor k := by
  norm_num [Growth.Y,envzACRValue,vary,replaceRates,Mobile.capture,Function.update,factor]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem low_occupancy (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    ∃ ρ > 0, ∀ C D, 0 < C → 0 < D → C/(D+k 4) ≤ ρ →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (vary k C D (k 8)) m E R := by
  obtain ⟨a,pa,h⟩ := ratio_cutoff hk he (show R/2 < R by linarith)
  have p := factor_pos hk
  refine ⟨min a (R/2/factor k),lt_min pa (div_pos (half_pos hr) p),?_⟩
  intro C D cp dp le
  obtain ⟨ca,cy⟩ := le_min_iff.mp le
  apply h C D _ cp dp (hk 8) le_rfl ca
  rw [linear]
  exact (le_div_iff₀ p).mp cy

theorem fast_return (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    ∃ D₀ > 0, ∀ D, D₀ ≤ D → ∀ m, 0 ≤ m →
      Cut.ClassGlobal (vary k (k 2) D (k 8)) m E R := by
  obtain ⟨ρ,p,h⟩ := low_occupancy hk he hr
  have pp := div_pos (hk 2) p
  refine ⟨_,pp,?_⟩
  intro D hd
  have dp := pp.trans_le hd
  apply h _ _ (hk 2) dp
  rw [div_le_iff₀' (add_pos dp (hk 4))]
  linarith only [(div_le_iff₀ p).mp hd,mul_pos p (hk 4)]

theorem prescribed_ratio (hk : ∀ i, 0 < k i) (he : 0 < E) {y₀ y₁ : ℝ}
    (lo : 0 < y₀) (hi : y₁ < R) :
    ∃ ρ > 0, ∀ C D, 0 < C → 0 < D → C/(D+k 4) ≤ ρ → ∀ y ∈ Icc y₀ y₁,
      let K := k 8*(C/(D+k 4)*factor k)/y
      0 < K ∧ Growth.Y (vary k C D K) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (vary k C D K) m E R := by
  obtain ⟨a,pa,h⟩ := ratio_cutoff hk he hi
  have p := factor_pos hk
  refine ⟨min a (y₀/factor k),lt_min pa (div_pos lo p),?_⟩
  intro C D cp dp le y hy K
  obtain ⟨ca,cy⟩ := le_min_iff.mp le
  have py := lo.trans_le hy.1
  have b := div_pos cp (add_pos dp (hk 4))
  have kp : 0 < K := div_pos (mul_pos (hk 8) (mul_pos b p)) py
  have kb : K ≤ k 8 := (div_le_iff₀ py).mpr
    (mul_le_mul_of_nonneg_left (((le_div_iff₀ p).mp cy).trans hy.1) (hk 8).le)
  have eq : Growth.Y (vary k C D K) = y := by
    have h0 := hk 0
    have h1 := hk 1
    have h4 := hk 4
    have h8 := hk 8
    have h9 := hk 9
    have h10 := hk 10
    norm_num [Growth.Y,envzACRValue,vary,replaceRates,Mobile.capture,Function.update,K,factor]
    field_simp
  exact ⟨kp,eq,h C D K cp dp kp kb ca (eq.le.trans hy.2)⟩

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
#print axioms Rim.Window.LowInput.low_occupancy
#print axioms Rim.Window.LowInput.fast_return
#print axioms Rim.Window.LowInput.prescribed_ratio
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
