import NetSlowCoreBoundaryRayCost
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

local notation "F₀" => velocity trialK 0 trialE trialR
local notation "J₀" => fderiv ℝ F₀
local notation "K₀" => trialK
local notation "E₀" => trialE
local notation "R₀" => trialR
local notation "p₀" => trialP

theorem Ray.control (r : Ray) {P : Pair → ℝ} (cp : ContDiff ℝ 1 P)
    (flat : ∀ v, P (p₀,v) = P (p₀,0)) (hn : r.along p₀ ≠ 0) (g : 5 < r.across p₀ + r.along p₀)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ i, 0 < r.state s i) ∧ dist (r.state s) p₀ < ε ∧
      5 < r.cost P s ∧ |r.along (r.state s) - r.along p₀| < |r.along p₀| := by
  have eq : r.state 0 = p₀ := by simp [Ray.state]
  have p : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, 0 < r.state s i := by
    apply eventually_all.mpr
    intro i
    have b : 0 < r.state 0 i := eq.symm ▸ trial_parameters.2.1.1 i
    exact ((continuous_apply i).comp r.state_cont).continuousAt.eventually (lt_mem_nhds b)
  have b : Tendsto r.state (𝓝 0) (𝓝 p₀) := eq ▸ r.state_cont.continuousAt (x := 0)
  have j := (r.cost_cont cp).continuousAt (x := 0)
  rw [← r.cost_origin cp flat] at g
  have cj := (smooth_velocity K₀ 0 E₀ R₀).continuous_fderiv (by norm_num)
  have ca : Continuous r.along := by unfold Ray.along sigma; fun_prop
  have u := (ca.continuousAt.tendsto.comp b).eventually
    (Metric.ball_mem_nhds _ (abs_pos.mpr hn))
  apply Eventually.filter_mono nhdsWithin_le_nhds
  exact p.and ((b.eventually (Metric.ball_mem_nhds _ pe)).and
    ((j.eventually (lt_mem_nhds g)).and (by simpa only [Metric.mem_ball,Real.dist_eq,Function.comp_apply] using u)))

end Rim
#print axioms Rim.Ray.control
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
