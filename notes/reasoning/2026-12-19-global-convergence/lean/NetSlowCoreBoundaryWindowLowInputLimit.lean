import NetSlowCoreBoundaryWindowLowInputChoice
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

open Mobile

def replaceRates (k : Nine.Rates) (c K : ℝ) : Nine.Rates :=
  Function.update (capture k c) 8 K

theorem identity_rate (hk : ∀ i, 0 < k i) : k 8*β k*Growth.Y k = ratio k*k 0 := by
  have a := hk 1
  have b := hk 3
  have c := hk 4
  have f := hk 8
  have g := hk 9
  have i := hk 10
  unfold β Growth.Y envzACRValue ratio
  field_simp

set_option maxHeartbeats 4000000 in
theorem parameter_limit (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∀ᶠ c in 𝓝 (0:ℝ), 0 < c → ∀ K, 0 < K → K ≤ k 8 →
      Growth.Y (replaceRates k c K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (replaceRates k c K) m E R := by
  obtain ⟨ε,η,U,ep,p,up,one,room,lim,cap,x,y⟩ := choose_scales hk he hy
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h10 := hk 10
  have small : ∀ᶠ c in 𝓝 (0:ℝ), c*k 4 < ε/100*(k 1*(k 3+k 4)) ∧
      c*k 4*k 0 < ε^2*k 10/800*(k 1*(k 3+k 4)) ∧
      100*c < ε*(k 3+k 4) ∧
      100*c < ε*k 7 ∧
      100*c < ε*k 10 ∧
      c*k 4 < η*(k 1*(k 3+k 4)) ∧
      c < η*k 10 ∧
      c < η*(k 3+k 4) ∧
      c+2*(k 5*U) < η*k 7 ∧
      (c+2*(k 5*U))*(k 6+k 7) < η*k 5*(ε*E/2)*k 7 ∧
      2*c < k 1 ∧
      2*c*k 0 < η*k 1*k 10 ∧
      2*c*k 4 < η*k 1*k 10 ∧
      4*c*E < k 7*U ∧
      40*c*(k 6+k 7) < ε^2*k 5*k 7*U := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by try simp only [mul_zero,zero_mul,zero_add]
            first | exact x | exact y | positivity)
  filter_upwards [small] with c hc
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := hc
  intro cp K kp kle bd m hm
  have pos : ∀ i, 0 < replaceRates k c K i := by
    intro i
    by_cases hi : i = 8
    · simpa [replaceRates,hi] using kp
    simpa [replaceRates,hi] using capture_pos hk cp i
  have den := mul_pos h1 (add_pos h3 h4)
  have g : Gap (replaceRates k c K) E R ε := by
    refine ⟨ep,one,?_,?_,?_,?_,?_,?_⟩
    · linarith only [room,mul_le_mul_of_nonneg_left bd (show 0 ≤ 1+ε/9 by positivity)]
    · norm_num [ratio,replaceRates,Mobile.capture,Function.update]
      exact (div_le_iff₀ den).mpr a0.le
    · rw [identity_rate pos,ratio,div_mul_eq_mul_div]
      norm_num [replaceRates,Mobile.capture,Function.update]
      exact (div_le_iff₀ den).mpr a1.le
    · simpa [replaceRates,Mobile.capture,Function.update] using a2.le
    · simpa [replaceRates,Mobile.capture,Function.update] using a3.le
    · simpa [replaceRates,Mobile.capture,Function.update] using a4.le
  apply global (U:=U) pos hm he p g
  refine ⟨lim,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [ratio,replaceRates,Mobile.capture,Function.update]
    exact (div_le_iff₀ den).mpr a5.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a6.le
  · norm_num [replaceRates,Mobile.capture,Function.update]
    linarith only [cap,mul_le_mul_of_nonneg_right kle (mul_pos p he).le]
  · simpa [replaceRates,Mobile.capture,Function.update] using a7.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a8.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a9.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a10.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a11.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a12.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a13.le
  · simpa [replaceRates,Mobile.capture,Function.update] using a14.le

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.parameter_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
