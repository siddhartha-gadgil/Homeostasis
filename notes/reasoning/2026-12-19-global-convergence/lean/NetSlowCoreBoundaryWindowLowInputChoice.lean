import NetSlowCoreBoundaryWindowLowInputGlobal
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

theorem positive_choice {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ x > 0, P x := by
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

theorem choose_scales (hk : ∀ i, 0 < k i) (he : 0 < E) {Y : ℝ} (hy : Y < R) :
    ∃ ε η U : ℝ, 0 < ε ∧ 0 < η ∧ 0 < U ∧ ε ≤ 1 ∧ (1+ε/9)*Y+ε*E ≤ R ∧
      η ≤ 1/100 ∧ 100*η*k 1 ≤ k 0 ∧ Margin k η ∧
      2*(k 5*U) < η*k 7 ∧ 2*(k 5*U)*(k 6+k 7) < η*k 5*(ε*E/2)*k 7 := by
  have a : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1 ∧ (1+ε/9)*Y+ε*E < R := by
    apply Filter.Eventually.and
    · exact gt_mem_nhds one_pos
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hy)
  obtain ⟨ε,ep,one,room⟩ := positive_choice a
  have b : ∀ᶠ η in 𝓝 (0:ℝ), η < 1/100 ∧ 100*η*k 1 < k 0 ∧ 4000*η*(k 9+3*k 10) < min (k 9) (k 10) := by
    apply Filter.Eventually.and
    · exact gt_mem_nhds (by norm_num)
    apply Filter.Eventually.and
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hk 0)
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (by simpa using lt_min (hk 9) (hk 10))
  obtain ⟨η,p,lim,ex,cap⟩ := positive_choice b
  have c : ∀ᶠ U in 𝓝 (0:ℝ), 2*(k 5*U) < η*k 7 ∧
      2*(k 5*U)*(k 6+k 7) < η*k 5*(ε*E/2)*k 7 := by
    have h := hk 5
    have j := hk 7
    apply Filter.Eventually.and <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; positivity)
  obtain ⟨U,up,x,y⟩ := positive_choice c
  exact ⟨ε,η,U,ep,p,up,one.le,room.le,lim.le,ex.le,cap.le,x,y⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.choose_scales
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
