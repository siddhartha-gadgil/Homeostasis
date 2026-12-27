import NetClosedProfileEnergy
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition
theorem cone : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε →
    ∀ (s L b : ℝ), 0 < s → 1 ≤ L → p 3 ≤ b →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 ≤ m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • stretch p L b) → envzCons (s • stretch p L b) = ![E,R] →
    Chemical.Stable k m E R (s • stretch p L b) := by
  obtain ⟨ε,pe,h⟩ := Metric.eventually_nhds_iff.mp (near_pos.and (Partition.nearby.and (around.and margin)))
  refine ⟨ε,pe,?_⟩
  intro p hp s L b hs hl hb k m E R hk hm he hr eq tx
  obtain ⟨pos,test,box,a⟩ := h hp
  rcases hm.eq_or_lt with hz|hm
  · subst m
    apply quadratic hk he hr eq tx (k 10/(k 0+0)) (coeff p L k 0)
    intro x hx fr ne
    exact ClosedProfile.row pos box hl hb hk rfl hs eq tx a hx fr ne
  obtain ⟨x,hx,st⟩ := Partition.stable pos test box hl hb hk hm he hr hs eq
  exact (Growth.unique_equilibrium hk hm he hr).unique hx eq ▸
    (show Chemical.Stable k m E R x from st)

#print axioms cone
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
