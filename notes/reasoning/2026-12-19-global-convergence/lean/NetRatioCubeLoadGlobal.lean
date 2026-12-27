import NetRatioCubeLoadLowRow
import NetRatioCubeLoadFast
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube.Load
open Coupled Coupled.Wide Profile Cube

local notation "Obs" => C(pool E R,ℝ)
set_option maxHeartbeats 3000000 in
theorem low {L b : ℝ} (hl : 1 ≤ L) (hb : 10 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • lifted L b))
    (cap : k 10 ≤ 80*(m*L)) :
    Robust.good (k,m,E,R) := by
  have pl : 0 < L := by linarith
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R (s • lifted L b) phos
  let en : Lin → Obs := energy k m E R (s • lifted L b)
  let f := (24000*(m*L)/(k 0+m)) • en stock + (88/(1+extra L m (k 10) b)*(1-atp k m)) • en mid + (39/(1+extra L m (k 10) b)) • en total +
    (cc m (m*L) (k 10)*(1-damp L (slow k m))) • en (pick 5) +
    (ch m (m*L) (k 10)*(1-damp L (off k m))) • en (pick 7) +
    (1/L) • en phos + (m/2/L) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := below fun x => slow_row hl hb hk hm hs hp cap x.property
  unfold f en at bound
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at bound
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right bound (by positivity : 0 < m/2/L))

theorem stable {L b : ℝ} (hl : 1 ≤ L) (hb : 10 ≤ b)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • lifted L b)) :
    Robust.good (k,m,E,R) := by
  rcases le_total (k 10) (80*(m*L)) with h|h
  · exact low hl hb hk hm he hr hs hp h
  exact fast hl hb hk hm he hr hs hp h

#print axioms stable
end RatioCube.Load
end
end GlobalEnvZ.Crossing.Net
