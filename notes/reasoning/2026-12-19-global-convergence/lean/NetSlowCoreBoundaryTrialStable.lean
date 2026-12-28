import NetSlowCoreBoundaryTrialSlope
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
local notation "X₀" => trialX
local notation "U₀" => (trialX,direction trialV)

theorem trial_global : Cut.ClassGlobal trialK 0 trialE trialR := by
  obtain ⟨⟨hk,hm,he,hr⟩,hp,tp,ab,fr,comp⟩ := trial_parameters
  let f := (trialP 6 + trialP 7) / trialR
  have eq : trialP 6 + trialP 7 = f * trialR := (div_mul_cancel₀ _ hr.ne').symm
  have t : Sensor.ratio trialK + 9 * (0 / (trialK 9 + trialK 10)) ≤ 6 / 5 := by
    rw [Sensor.ratio,comp]
    norm_num
  have u := measured_uniform _ _ _ _ _ _ hk hm he hp tp ab eq fr.1 fr.2 (.inl t)
  refine ⟨trialP,hp,tp,?_,u,measured_stable _ _ _ _ _ _ hk hm he hp tp ab eq fr.1 fr.2 (.inl t)⟩
  intro y hy dy
  apply Metric.tendsto_atTop.mpr
  intro ε pe
  obtain ⟨T,_,l⟩ := u {y 0} isCompact_singleton (by simpa using hy) ε pe
  exact ⟨T,l y rfl dy⟩

theorem trial_obstruction (c : ℝ) :
    ∃ u ∈ liftSet trialK 0 trialE trialR (pool trialE trialR), F₀ u.1 ≠ 0 ∧
      0 < speed trialK 0 trialE trialR u * instant trialK 0 trialE trialR u +
        c * longitudinal trialK 0 trialE trialR u.1 := by
  rcases le_total c 1 with lo|hi
  · refine ⟨(free trialE trialR,direction probe),
      probe_mem trial_parameters.1.2.2.1 trial_parameters.1.2.2.2,?_,?_⟩
    · intro e
      rw [free_velocity] at e
      have j := congrFun e 0
      norm_num [pulse,trialK,trialE] at j
    rw [free_area]
    norm_num [trialK,pulse,size,Fin.sum_univ_succ,loss,trialE,trialR]
    linarith
  refine ⟨U₀,trial_mem,?_,?_⟩
  · intro e
    rw [trial_velocity] at e
    have j := congrFun e 1
    norm_num [trialPulse,trialE] at j
  rw [trial_instant]
  have b : 0 ≤ speed trialK 0 trialE trialR U₀ := by
    unfold speed size
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have a := trial_long
  change 0 < speed trialK 0 trialE trialR U₀ * (-2) + c * longitudinal trialK 0 trialE trialR X₀
  nlinarith

end Rim
#print axioms Rim.trial_global
#print axioms Rim.trial_obstruction
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
