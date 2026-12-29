import NetSlowCoreBoundaryWindowLowInputTarget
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

theorem branch_cutoff (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∃ ρ > 0, ∃ q > 0, ∀ C D F K, 0 < C → 0 < D → 0 < F → 0 < K → K ≤ k 8 →
      C*F/(D+F) ≤ q → min C F/(D+F) ≤ ρ → Growth.Y (branch k C D F K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨ρ,p,l⟩ := branch_limit hk he hy
  obtain ⟨a,pa,le⟩ := Metric.eventually_nhds_iff.mp l
  refine ⟨ρ,p,a/2,half_pos pa,?_⟩
  intro C D F K cp dp fp kp kb bd
  have j : dist (C*F/(D+F)) 0 < a := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (mul_pos cp fp) (add_pos dp fp))]
    linarith
  exact le j C D F K cp dp fp kp kb rfl

def multiplier (k : Nine.Rates) := k 0*(k 9+k 10)/(k 1*k 8*k 10)

theorem multiplier_pos (hk : ∀ i, 0 < k i) : 0 < multiplier k :=
  div_pos (mul_pos (hk 0) (add_pos (hk 9) (hk 10))) (mul_pos (mul_pos (hk 1) (hk 8)) (hk 10))

theorem low_flux (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    ∃ ρ > 0, ∃ q > 0, ∀ C D F, 0 < C → 0 < D → 0 < F →
      C*F/(D+F) ≤ q → min C F/(D+F) ≤ ρ →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F (k 8)) m E R := by
  obtain ⟨ρ,p,a,pa,l⟩ := branch_cutoff hk he (show R/2 < R by linarith)
  have h := multiplier_pos hk
  refine ⟨ρ,p,min a (R/2/multiplier k),lt_min pa (div_pos (half_pos hr) h),?_⟩
  intro C D F cp dp fp bd sel
  obtain ⟨le,x⟩ := le_min_iff.mp bd
  apply l C D F _ cp dp fp (hk 8) le_rfl le sel
  have e : Growth.Y (branch k C D F (k 8)) = C*F/(D+F)*multiplier k := by
    norm_num [Growth.Y,envzACRValue,branch,vary,replaceRates,Mobile.capture,Function.update,multiplier]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e]
  exact (le_div_iff₀ h).mp x

theorem slow_phosphorylation (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    ∃ F₀ > 0, ∀ F, 0 < F → F ≤ F₀ →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (Function.update k 4 F) m E R := by
  obtain ⟨ρ,p,q,pq,h⟩ := low_flux hk he hr
  refine ⟨min (q*k 3/k 2) (ρ*k 3),lt_min (div_pos (mul_pos pq (hk 3)) (hk 2)) (mul_pos p (hk 3)),?_⟩
  intro F fp bd
  have e : branch k (k 2) (k 3) F (k 8) = Function.update k 4 F := by
    unfold branch
    rw [unchanged]
    simp [replaceRates,Mobile.capture]
  rw [← e]
  apply h _ _ F (hk 2) (hk 3) fp
  · rw [div_le_iff₀ (add_pos (hk 3) fp)]
    linarith only [(le_div_iff₀ (hk 2)).mp (le_min_iff.mp bd).1,mul_pos pq fp]
  rw [div_le_iff₀ (add_pos (hk 3) fp)]
  linarith only [(le_min_iff.mp bd).2,min_le_right (k 2) F,mul_pos p fp]

theorem prescribed_flux (hk : ∀ i, 0 < k i) (he : 0 < E) {y₀ y₁ : ℝ}
    (lo : 0 < y₀) (hi : y₁ < R) :
    ∃ ρ > 0, ∃ q > 0, ∀ C D F, 0 < C → 0 < D → 0 < F →
      C*F/(D+F) ≤ q → min C F/(D+F) ≤ ρ → ∀ y ∈ Icc y₀ y₁,
      let K := k 8*(C*F/(D+F)*multiplier k)/y
      0 < K ∧ Growth.Y (branch k C D F K) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨ρ,rp,a,pa,h⟩ := branch_cutoff hk he hi
  have p := multiplier_pos hk
  refine ⟨ρ,rp,min a (y₀/multiplier k),lt_min pa (div_pos lo p),?_⟩
  intro C D F cp dp fp le sel y hy K
  obtain ⟨ca,cy⟩ := le_min_iff.mp le
  have py := lo.trans_le hy.1
  have b := div_pos (mul_pos cp fp) (add_pos dp fp)
  have kp : 0 < K := div_pos (mul_pos (hk 8) (mul_pos b p)) py
  have kb : K ≤ k 8 := (div_le_iff₀ py).mpr
    (mul_le_mul_of_nonneg_left (((le_div_iff₀ p).mp cy).trans hy.1) (hk 8).le)
  have eq : Growth.Y (branch k C D F K) = y := by
    have h0 := hk 0
    have h1 := hk 1
    have h8 := hk 8
    have h9 := hk 9
    have h10 := hk 10
    norm_num [Growth.Y,envzACRValue,branch,vary,replaceRates,Mobile.capture,Function.update,K,multiplier]
    field_simp
  exact ⟨kp,eq,h C D F K cp dp fp kp kb ca sel (eq.le.trans hy.2)⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.branch_cutoff
#print axioms Rim.Window.LowInput.low_flux
#print axioms Rim.Window.LowInput.slow_phosphorylation
#print axioms Rim.Window.LowInput.prescribed_flux
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
