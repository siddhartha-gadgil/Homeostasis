import NetProfileScale
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

theorem cone : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε → ∀ s : ℝ, 0 < s →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • p) → k 10 ≤ 80*m → Robust.good (k,m,E,R) := by
  obtain ⟨ε,pe,h⟩ := Metric.eventually_nhds_iff.mp nearby
  refine ⟨ε,pe,?_⟩
  intro p close s hs k m E R hk hm he hr hp cap
  have tx := Critical.equilibrium_totals hm _ hp.2
  have r : amount (s • p) = R := congrFun tx 1
  have eq : s*amount p = R := by rw [← r]; simp [amount]; ring
  have w := scale_test hs (h close)
  rw [eq] at w
  exact stable hk hm he hr hp ((div_le_iff₀ hm).mpr (by linarith only [cap])) w

theorem free_rates {A D I N O : ℝ} (hm : 0 < m) (ha : 0 < A) (hd : 0 < D)
    (hi : 0 < I) (hn : 0 < N) (ho : 0 < O) (cap : O ≤ 80*m) :
    let k := build sample m A D I N O
    (∀ j, 0 < k j) ∧ Growth.PositiveSteady k m 22 800 sample ∧ Robust.good (k,m,22,800) := by
  have p : ∀ j, 0 < sample j := by intro j; fin_cases j <;> norm_num [sample]
  have tx : envzCons sample = ![22,800] := by ext i; fin_cases i <;> norm_num [envzCons,sample]
  obtain ⟨hk,hp⟩ := realize p tx hm ha hd hi hn ho
  exact ⟨hk,hp,sample_global hk hm hp cap⟩

#print axioms cone
#print axioms free_rates
end Profile
end
end GlobalEnvZ.Crossing.Net
