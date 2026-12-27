import NetProfileMargin
import NetProfileRealize
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

theorem nearby : ∀ᶠ p in 𝓝 sample, test p (amount p) 40 weights := by
  have hp : ∀ j, 0 < sample j := by intro j; fin_cases j <;> norm_num [sample]
  have h : ∀ᶠ p in 𝓝 sample,
      ∀ o ∈ ({0,2*40} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
      ∀ z ∈ ({(0,0),(1,0),(0,1)} : Set (ℝ × ℝ)),
        check p weights 40 (delivery p o) (supply p o) l d
          (z.1*amount p) (z.2*amount p) := by
    apply (eventually_all_finite (by simp)).mpr
    intro o ho
    apply (eventually_all_finite (by simp)).mpr
    intro l hl
    apply (eventually_all_finite (by simp)).mpr
    intro d hd
    apply (eventually_all_finite (by simp)).mpr
    intro z hz
    exact open_check sample hp weights 40 o l d z.1 z.2 (margin o ho l hl d hd z hz)
  filter_upwards [h] with p ht
  intro o ho l hl d hd z hz
  specialize ht o ho l hl d hd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · simpa using ht (0,0) (by simp)
  · simpa using ht (1,0) (by simp)
  simpa using ht (0,1) (by simp)

theorem neighborhood : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R p → k 10 ≤ 80*m → Robust.good (k,m,E,R) := by
  obtain ⟨ε,pe,h⟩ := Metric.eventually_nhds_iff.mp nearby
  refine ⟨ε,pe,?_⟩
  intro p close k m E R hk hm he hr hp cap
  have tx := Critical.equilibrium_totals hm p hp.2
  have r : amount p = R := congrFun tx 1
  have w := h close
  rw [r] at w
  exact stable hk hm he hr hp ((div_le_iff₀ hm).mpr (by linarith only [cap])) w

#print axioms nearby
#print axioms neighborhood
end Profile
end
end GlobalEnvZ.Crossing.Net
