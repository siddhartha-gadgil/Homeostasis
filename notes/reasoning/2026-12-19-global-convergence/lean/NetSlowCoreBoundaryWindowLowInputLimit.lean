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

def vary (k : Nine.Rates) (C D K : ℝ) := Function.update (replaceRates k C K) 3 D

theorem unchanged (k : Nine.Rates) (C K : ℝ) :
    vary k C (k 3) K = replaceRates k C K := by
  have e : k 3 = replaceRates k C K 3 := by norm_num [replaceRates,Mobile.capture,Function.update]
  unfold vary
  rw [e,Function.update_eq_self]

def branch (k : Nine.Rates) (C D F K : ℝ) := Function.update (vary k C D K) 4 F

theorem branch_eq (k : Nine.Rates) (C D K : ℝ) :
    branch k C D (k 4) K = vary k C D K := by
  have e : k 4 = vary k C D K 4 := by norm_num [vary,replaceRates,Mobile.capture,Function.update]
  unfold branch
  rw [e,Function.update_eq_self]

set_option maxHeartbeats 5000000 in
theorem branch_limit (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∃ ρ > 0, ∀ᶠ c in 𝓝 (0:ℝ), ∀ C D F K, 0 < C → 0 < D → 0 < F → 0 < K →
      K ≤ k 8 → C*F/(D+F) = c → min C F/(D+F) ≤ ρ →
      Growth.Y (branch k C D F K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (branch k C D F K) m E R := by
  obtain ⟨ε,η,U,ep,p,up,one,room,lim,ex,cap,x,y⟩ := choose_scales hk he hy
  have h1 := hk 1
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h10 := hk 10
  have small : ∀ᶠ c in 𝓝 (0:ℝ), c < ε/100*k 1 ∧
      c*k 0 < ε^2*k 10/800*k 1 ∧
      100*c < ε*k 7 ∧
      100*c < ε*k 10 ∧
      c < η*k 1 ∧
      c < η*k 10 ∧
      c+2*(k 5*U) < η*k 7 ∧
      (c+2*(k 5*U))*(k 6+k 7) < η*k 5*(ε*E/2)*k 7 ∧
      2*c < k 1 ∧
      2*c*k 0 < η*k 1*k 10 ∧
      2*c < η*k 1 ∧
      4*c*E < k 7*U ∧
      40*c*(k 6+k 7) < ε^2*k 5*k 7*U := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by try simp only [mul_zero,zero_mul,zero_add]
            first | exact x | exact y | positivity)
  refine ⟨min (ε/100) η,lt_min (by positivity) p,?_⟩
  filter_upwards [small] with c hc
  obtain ⟨a0,a1,a3,a4,a5,a6,a8,a9,a10,a11,a12,a13,a14⟩ := hc
  intro C D F K cp dp fp kp kle link sel bd m hm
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
  have sm := (div_le_iff₀ den).mp sel
  have sb : 100*min ((branch k C D F K) 2) ((branch k C D F K) 4) ≤
      ε*((branch k C D F K) 3+(branch k C D F K) 4) := by
    norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
    linarith only [sm,mul_le_mul_of_nonneg_right (min_le_left (ε/100) η) den.le]
  have g : Gap (branch k C D F K) E R ε := by
    refine ⟨ep,one,?_,?_,?_,?_,?_⟩
    · linarith only [room,mul_le_mul_of_nonneg_left bd (show 0 ≤ 1+ε/9 by positivity)]
    · rw [rat]
      exact (div_le_iff₀ h1).mpr a0.le
    · rw [identity_rate pos,rat,div_mul_eq_mul_div]
      norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
      exact (div_le_iff₀ h1).mpr a1.le
    · rw [inp]
      simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a3.le
    · rw [inp]
      simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a4.le
  apply global (U:=U) pos hm he p g sb
  refine ⟨lim,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rat]
    exact (div_le_iff₀ h1).mpr a5.le
  · rw [inp]
    simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using a6.le
  · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
    linarith only [cap,mul_le_mul_of_nonneg_right kle (mul_pos p he).le]
  · norm_num [branch,vary,replaceRates,Mobile.capture,Function.update]
    exact min_le_iff.mp (sm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) den.le))
  · simpa [branch,vary,replaceRates,Mobile.capture,Function.update] using ex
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

theorem ratio_limit (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ C D K, 0 < C → 0 < D → 0 < K → K ≤ k 8 → C/(D+k 4) = c →
      Growth.Y (vary k C D K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (vary k C D K) m E R := by
  obtain ⟨ρ,rp,l⟩ := branch_limit hk he hy
  have t : Tendsto (fun c : ℝ => c*k 4) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).mul_const (k 4)
  filter_upwards [t.eventually l,gt_mem_nhds rp] with c hc cr
  intro C D K cp dp kp kle link
  have q : C*k 4/(D+k 4) = c*k 4 := by rw [← link,div_mul_eq_mul_div]
  have sel : min C (k 4)/(D+k 4) ≤ ρ := by
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (add_pos dp (hk 4)).le).trans (link.le.trans cr.le)
  simpa only [branch_eq] using hc C D (k 4) K cp dp (hk 4) kp kle q sel

theorem parameter_limit (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∀ᶠ c in 𝓝 (0:ℝ), 0 < c → ∀ K, 0 < K → K ≤ k 8 →
      Growth.Y (replaceRates k c K) ≤ Y →
      ∀ m, 0 ≤ m → Cut.ClassGlobal (replaceRates k c K) m E R := by
  have t : Tendsto (fun c : ℝ => c/(k 3+k 4)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).div_const (k 3+k 4)
  filter_upwards [t.eventually (ratio_limit hk he hy)] with c h
  intro cp K kp le
  simpa only [unchanged] using h c (k 3) K cp (hk 3) kp le rfl

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.parameter_limit
#print axioms Rim.Window.LowInput.ratio_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
