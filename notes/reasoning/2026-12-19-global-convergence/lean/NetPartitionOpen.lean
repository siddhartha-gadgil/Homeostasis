import NetPartition
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

set_option maxHeartbeats 1500000 in
theorem open_check (t l d m o u v : ℝ)
    (h : piv sample t l d m o (u*amount sample) (v*amount sample) 1) :
    ∀ᶠ p in 𝓝 sample, piv p t l d m o (u*amount p) (v*amount p) 0 := by
  have hj : ContinuousAt (fun q : Species => J q 1 o) sample := by
    unfold J; fun_prop (disch := norm_num [sample])
  have hf : ContinuousAt (fun q : Species => F q m 1 o) sample := by
    unfold F; fun_prop (disch := norm_num [sample])
  have ha : ContinuousAt amount sample := by unfold amount; fun_prop
  have a : ContinuousAt (fun q : Species => 40/q 0) sample :=
    continuousAt_const.div (continuous_apply _).continuousAt (by norm_num [sample])
  have b : ContinuousAt (fun q : Species => J q 1 o/q 3) sample :=
    hj.div (continuous_apply _).continuousAt (by norm_num [sample])
  unfold piv
  dsimp only
  simp only [sub_zero]
  apply open_pivots
  all_goals first | exact h | fun_prop (disch := norm_num [sample])

theorem nearby : ∀ᶠ p in 𝓝 sample, tests p 0 := by
  unfold tests
  apply (eventually_all_finite (by simp)).mpr
  intro t ht
  apply (eventually_all_finite (by simp)).mpr
  intro l hl
  apply (eventually_all_finite (by simp)).mpr
  intro d hd
  apply (eventually_all_finite (by simp)).mpr
  intro m hm
  apply (eventually_all_finite (by simp)).mpr
  intro o ho
  apply (eventually_all_finite (by simp)).mpr
  intro z hz
  exact open_check t l d m o z.1 z.2 (check96 t ht l hl d hd m hm o ho z hz)

#print axioms nearby
end Partition
end
end GlobalEnvZ.Crossing.Net
