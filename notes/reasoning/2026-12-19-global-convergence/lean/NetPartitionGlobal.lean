import NetPartitionBound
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
theorem fast {L b : ℝ} (pos : ∀ j, 0 < p j) (ok : boxes p) (hl : 1 ≤ L) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • stretch p L b))
    (cap : 80*(m*L) ≤ k 10) :
    Robust.good (k,m,E,R) := by
  have pl : 0 < L := by linarith
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R (s • stretch p L b) phos
  let q := storage p L b k m
  let en : Lin → Obs := energy k m E R (s • stretch p L b)
  let f := (k 10/(k 0+m)) • en stock + q.a • en mid + q.d • en total +
    q.e • en (pick 5) + q.f • en (pick 7) + q.w • en phos +
    q.b • Wide.pair k m s (stretch p L b) mid total + q.g • Wide.pair k m s (stretch p L b) mid phos + q.h • Wide.pair k m s (stretch p L b) total phos +
    q.t • Wide.pair k m s (stretch p L b) mid (pick 7) + q.u • Wide.pair k m s (stretch p L b) mid (pick 5) +
    q.v • Wide.pair k m s (stretch p L b) total (pick 5) + q.n • Wide.pair k m s (stretch p L b) total (pick 7) +
    q.s • Wide.pair k m s (stretch p L b) (pick 5) (pick 7) +
    q.i • Wide.pair k m s (stretch p L b) (pick 5) phos + q.j • Wide.pair k m s (stretch p L b) (pick 7) phos + (m/100000000/L) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := by
    apply below
    intro x
    let z := x.val-(s • stretch p L b)
    let v := velocity k m E R x.val
    have a := row pos ok hl hb hk hm hs hp cap x.property
    dsimp only at a
    apply le_trans _ a
    apply le_of_eq
    simp only [f,en,Wide.pair,P,dev,energy,add_apply,sub_apply,
      smul_apply,mul_apply,ContinuousMap.coe_mk,
      smul_eq_mul]
    change _ = k 10/(k 0+m)*(stock z*stock v) +
      Coupled.work q (mid z) (total z) (pick 5 z) (pick 7 z) (phos z) (mid v) (total v) (pick 5 v) (pick 7 v) (phos v) +
        m/100000000/L*(phos z*phos z)
    unfold Coupled.work z v
    ring
  unfold f en at bound
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,Wide.pair_zero station,
    zero_add,mul_zero,add_zero] at bound
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right bound (by positivity : 0 < m/100000000/L))



#print axioms fast

theorem stable {L b : ℝ} (pos : ∀ j, 0 < p j) (a : tests p 0) (c : boxes p)
    (hl : 1 ≤ L) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • stretch p L b)) :
    Robust.good (k,m,E,R) := by
  rcases le_total (k 10) (80*(m*L)) with h|h
  · exact low pos a hl hb hk hm he hr hs hp h
  exact fast pos c hl hb hk hm he hr hs hp h

theorem cone : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε →
    ∀ (s L b : ℝ), 0 < s → 1 ≤ L → p 3 ≤ b →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • stretch p L b) → Robust.good (k,m,E,R) := by
  obtain ⟨ε,pe,h⟩ := Metric.eventually_nhds_iff.mp (near_pos.and (nearby.and around))
  refine ⟨ε,pe,?_⟩
  intro p hp s L b hs hl hb k m E R hk hm he hr
  exact stable (h hp).1 (h hp).2.1 (h hp).2.2 hl hb hk hm he hr hs

#print axioms stable
#print axioms cone
end Partition
end
end GlobalEnvZ.Crossing.Net
