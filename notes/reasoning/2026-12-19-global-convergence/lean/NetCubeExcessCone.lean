import NetCubeExcessSmall
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

def checks (p : Species) :=
  (∀ j, 0 < p j) ∧ Profile.test p (amount p) 40 Profile.weights ∧
    Flat.test p (amount p) 40 Profile.weights ∧ Cube.box p ∧ box p

theorem certificate (h : checks p) {b : ℝ} (hb : p 3 ≤ b)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • raise p b)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨pp,t,u,c,d⟩ := h
  rcases le_total (k 10) (80*m) with lo|hi
  · exact small pp hb hk hm he hr hs hp t u lo
  exact fast pp hb hk hm he hr hs hp d c hi

theorem center : ∀ᶠ p in 𝓝 sample, checks p := by
  have pos : ∀ᶠ p in 𝓝 sample, ∀ j, 0 < p j := by
    apply eventually_all.mpr
    intro j
    have a : ContinuousAt (fun p : Species => p j) sample := (continuous_apply j).continuousAt
    exact a.eventually (lt_mem_nhds (show 0 < sample j by fin_cases j <;> norm_num [sample]))
  exact pos.and (Profile.nearby.and (Flat.nearby.and (Cube.nearby.and nearby)))

theorem cone : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε → ∀ b : ℝ, p 3 ≤ b → ∀ s : ℝ, 0 < s →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • raise p b) → Robust.good (k,m,E,R) := by
  obtain ⟨ε,pe,h⟩ := Metric.eventually_nhds_iff.mp center
  exact ⟨ε,pe,fun _ close _ hb _ hs _ _ _ _ hk hm he hr hp =>
    certificate (h close) hb hk hm he hr hs hp⟩

theorem explicit_ray {b : ℝ} (hb : 10 ≤ b)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • ![1,2,5,b,597,3,199,1])) :
    Robust.good (k,m,E,R) :=
  certificate center.self_of_nhds hb hk hm he hr hs hp

#print axioms certificate
#print axioms cone
#print axioms explicit_ray
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
