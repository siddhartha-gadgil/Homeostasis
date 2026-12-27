import NetPartitionRow
import NetPartitionOpen
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

local notation "Obs" => C(pool E R,ℝ)
set_option maxHeartbeats 3000000 in
theorem low {L b : ℝ} (pos : ∀ j, 0 < p j) (ok : tests p 0) (hl : 1 ≤ L) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • stretch p L b))
    (cap : k 10 ≤ 80*(m*L)) :
    Robust.good (k,m,E,R) := by
  have pl : 0 < L := by linarith
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R (s • stretch p L b) phos
  let en : Lin → Obs := energy k m E R (s • stretch p L b)
  let f := (24000*(m*L)/(k 0+m)) • en stock + (88*frac p L b m (k 10)*(1-atp k m)) • en mid + (39*frac p L b m (k 10)) • en total +
    (cc p m (m*L) (k 10)*(1-damp L (p 4) (p 5) (slow k m))) • en (pick 5) +
    (ch p m (m*L) (k 10)*(1-damp L (p 6) (p 7) (off k m))) • en (pick 7) +
    (1/L) • en phos + (m/2/L) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := below fun x => slow_row pos ok hl hb hk hm hs hp cap x.property
  unfold f en at bound
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at bound
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right bound (by positivity : 0 < m/2/L))


theorem near_pos : ∀ᶠ p in 𝓝 sample, ∀ j, 0 < p j := by
  apply eventually_all.mpr
  intro i
  have a : ContinuousAt (fun p : Species => p i) sample := (continuous_apply i).continuousAt
  exact a.eventually (lt_mem_nhds (show 0 < sample i by fin_cases i <;> norm_num [sample]))

theorem cone_low : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε →
    ∀ (s L b : ℝ), 0 < s → 1 ≤ L → p 3 ≤ b →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • stretch p L b) → k 10 ≤ 80*(m*L) →
      Robust.good (k,m,E,R) := by
  obtain ⟨ε,pe,h⟩ := Metric.eventually_nhds_iff.mp (near_pos.and nearby)
  refine ⟨ε,pe,?_⟩
  intro p hp s L b hs hl hb k m E R hk hm he hr
  exact low (h hp).1 (h hp).2 hl hb hk hm he hr hs

#print axioms cone_low
end Partition
end
end GlobalEnvZ.Crossing.Net
