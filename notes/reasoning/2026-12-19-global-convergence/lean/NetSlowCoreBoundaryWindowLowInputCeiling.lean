import NetSlowCoreBoundaryWindowLowInputClosure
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

open Mobile

set_option maxHeartbeats 8000000 in
theorem narrow_cutoff (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)  :
    ∃ Y > 0, ∃ s > 0, ∀ C D F K, 0 < C → 0 < D → 0 < F → 0 < K →
      C ≤ s → K ≤ k 8 → Growth.Y (branch k C D F K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨ε,η,_,ep,p,_,one,room,lim,_,cap,_,_⟩ := choose_scales hk he (show R/2 < R by linarith)
  have h0 := hk 0
  have h1 := hk 1
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h10 := hk 10
  have first : ∀ᶠ σ in 𝓝 (0:ℝ), σ < η/100 ∧ 100*σ*k 1 < η*k 0 := by
    apply Filter.Eventually.and
    · exact gt_mem_nhds (by positivity)
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; positivity)
  obtain ⟨σ,sp,sm,ex⟩ := positive_choice first
  have c : ∀ᶠ U in 𝓝 (0:ℝ), 2*(k 5*U) < σ*k 7 ∧
      2*(k 5*U)*(k 6+k 7) < σ*k 5*(ε*E/2)*k 7 := by
    have h := hk 5
    have j := hk 7
    apply Filter.Eventually.and <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; positivity)
  obtain ⟨U,up,x,y⟩ := positive_choice c
  have small : ∀ᶠ c in 𝓝 (0:ℝ), c < ε/100*k 1 ∧
      c*k 0 < ε^2*k 10/800*k 1 ∧
      100*c < ε*k 7 ∧
      100*c < ε*k 10 ∧
      c < η*k 1 ∧
      c < η*k 10 ∧
      c+2*(k 5*U) < σ*k 7 ∧
      (c+2*(k 5*U))*(k 6+k 7) < σ*k 5*(ε*E/2)*k 7 ∧
      2*c < k 1 ∧
      2*c*k 0 < η*k 1*k 10 ∧
      2*c < η*k 1 ∧
      4*c*E < k 7*U ∧
      40*c*(k 6+k 7) < ε^2*k 5*k 7*U ∧
      200*c < ε*k 0 ∧
      200*c*(R+E) < ε*E*k 10 ∧
      20000*c*k 0 < ε^2*k 7*k 1 ∧
      400000*c*k 0*(k 6+k 7) < ε^3*k 7*k 5*E*k 1 ∧
      100*c < η*k 0 ∧ 100*c < η*k 10 := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by try simp only [mul_zero,zero_mul,zero_add]
            first | exact x | exact y | positivity)
  obtain ⟨s,ps,b0,b1,b3,b4,b5,b6,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := positive_choice small
  refine ⟨ε*R/204,by positivity,s,ps,?_⟩
  intro C D F K cp dp fp kp cs ks bd m hm
  have bd' : Growth.Y (branch k C D F K) ≤ R/2 := by linarith only [bd,mul_le_mul_of_nonneg_right one hr.le,hr]
  let c := C*F/(D+F)
  have link : C*F/(D+F) = c := rfl
  have q : c ≤ s := (div_le_iff₀ (add_pos dp fp)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right cs fp.le,mul_pos ps dp])
  have a0 : c < ε/100*k 1 := by
    exact lt_of_le_of_lt (by gcongr) b0
  have a1 : c*k 0 < ε^2*k 10/800*k 1 := by
    exact lt_of_le_of_lt (by gcongr) b1
  have a3 : 100*c < ε*k 7 := by
    exact lt_of_le_of_lt (by gcongr) b3
  have a4 : 100*c < ε*k 10 := by
    exact lt_of_le_of_lt (by gcongr) b4
  have a5 : c < η*k 1 := by
    exact lt_of_le_of_lt (by gcongr) b5
  have a6 : c < η*k 10 := by
    exact lt_of_le_of_lt (by gcongr) b6
  have a8 : c+2*(k 5*U) < σ*k 7 := by
    exact lt_of_le_of_lt (by gcongr) b8
  have a9 : (c+2*(k 5*U))*(k 6+k 7) < σ*k 5*(ε*E/2)*k 7 := by
    exact lt_of_le_of_lt (by gcongr) b9
  have a10 : 2*c < k 1 := by
    exact lt_of_le_of_lt (by gcongr) b10
  have a11 : 2*c*k 0 < η*k 1*k 10 := by
    exact lt_of_le_of_lt (by gcongr) b11
  have a12 : 2*c < η*k 1 := by
    exact lt_of_le_of_lt (by gcongr) b12
  have a13 : 4*c*E < k 7*U := by
    exact lt_of_le_of_lt (by gcongr) b13
  have a14 : 40*c*(k 6+k 7) < ε^2*k 5*k 7*U := by
    exact lt_of_le_of_lt (by gcongr) b14
  have a15 : 200*C < ε*k 0 := by
    exact lt_of_le_of_lt (by gcongr) b15
  have a16 : 200*C*(R+E) < ε*E*k 10 := by
    exact lt_of_le_of_lt (by gcongr) b16
  have a17 : 20000*c*k 0 < ε^2*k 7*k 1 := by
    exact lt_of_le_of_lt (by gcongr) b17
  have a18 : 400000*c*k 0*(k 6+k 7) < ε^3*k 7*k 5*E*k 1 := by
    exact lt_of_le_of_lt (by gcongr) b18
  have a19 : 100*C < η*k 0 := by
    exact lt_of_le_of_lt (by gcongr) b19
  have a20 : 100*C < η*k 10 := by
    exact lt_of_le_of_lt (by gcongr) b20
  have pos : ∀ i, 0 < branch k C D F K i := by
    intro i
    by_cases hf : i = 4
    · simpa [branch,hf] using fp
    simp only [branch,Function.update_of_ne hf]
    by_cases hd : i = 3
    · simpa [vary,hd] using dp
    by_cases hi : i = 8
    · simpa [vary,replaceRates,hi] using kp
    simpa [vary,replaceRates,hi,hd] using capture_pos hk cp i
  have den := add_pos dp fp
  have inp : input (branch k C D F K) = c := by
    norm_num [input,branch,vary,replaceRates,Mobile.capture,Function.update]
    exact link
  have rat : ratio (branch k C D F K) = c/k 1 := by
    norm_num [ratio,branch,vary,replaceRates,Mobile.capture,Function.update]
    rw [← link]
    field_simp
  have g : Gap (branch k C D F K) E R ε := by
    refine ⟨ep,one,?_,?_,?_,?_,?_⟩
    · linarith only [room,mul_le_mul_of_nonneg_left bd' (show 0 ≤ 1+ε/9 by positivity)]
    · rw [rat]
      exact (div_le_iff₀ h1).mpr a0.le
    · rw [identity_rate pos,rat,div_mul_eq_mul_div]
      norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
      exact (div_le_iff₀ h1).mpr a1.le
    · rw [inp]
      simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a3.le
    · rw [inp]
      simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a4.le
  have j : Narrow (branch k C D F K) E R ε := by
    refine ⟨ep,one,?_,g.gain,?_,?_,?_,?_,?_⟩
    · have r : ε*E ≤ R/2 := by linarith only [room,mul_pos ep hr]
      linarith only [mul_le_mul_of_nonneg_left r ep.le,bd]
    · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
      exact a15.le
    · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
      exact a16.le
    · rw [← identity_rate pos]
      exact g.drain
    · rw [rat]
      norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
      field_simp
      linarith only [a17]
    · rw [rat]
      norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
      field_simp
      linarith only [a18]
  apply narrow_global (U:=U) (σ:=σ) pos hm he p g j
  refine ⟨lim,?_,?_,?_,?_,?_,sp,sm.le,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rat]
    exact (div_le_iff₀ h1).mpr a5.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a6.le
  · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
    linarith only [cap,mul_le_mul_of_nonneg_right ks (mul_pos p he).le]
  · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
    exact ⟨a19.le,a20.le⟩
  · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
    exact ex.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a8.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a9.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a10.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a11.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a12.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a13.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a14.le

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.narrow_cutoff
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
