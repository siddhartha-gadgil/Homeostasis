import NetCubeRow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

local notation "Obs" => C(pool E R,ℝ)
set_option maxHeartbeats 3000000 in
theorem fast (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • p)) (h : box p)
    (cap : 80*m ≤ k 10) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R (s • p) phos
  let q := storage p k m
  let en : Lin → Obs := energy k m E R (s • p)
  let f := (k 10/(k 0+m)) • en stock + q.a • en mid + q.d • en total +
    q.e • en (pick 5) + q.f • en (pick 7) + q.w • en phos +
    q.b • Wide.pair k m s p mid total + q.g • Wide.pair k m s p mid phos + q.h • Wide.pair k m s p total phos +
    q.t • Wide.pair k m s p mid (pick 7) + q.u • Wide.pair k m s p mid (pick 5) +
    q.v • Wide.pair k m s p total (pick 5) + q.n • Wide.pair k m s p total (pick 7) +
    q.s • Wide.pair k m s p (pick 5) (pick 7) +
    q.i • Wide.pair k m s p (pick 5) phos + q.j • Wide.pair k m s p (pick 7) phos + (m/100000000) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := by
    apply below
    intro x
    let z := x.val-(s • p)
    let v := velocity k m E R x.val
    have a := row hk hm hs hp h cap x.property
    dsimp only at a
    apply le_trans _ a
    apply le_of_eq
    simp only [f,en,Wide.pair,P,dev,energy,add_apply,sub_apply,
      smul_apply,mul_apply,ContinuousMap.coe_mk,
      smul_eq_mul]
    change _ = k 10/(k 0+m)*(stock z*stock v) +
      Coupled.work q (mid z) (total z) (pick 5 z) (pick 7 z) (phos z) (mid v) (total v) (pick 5 v) (pick 7 v) (phos v) +
        m/100000000*(phos z*phos z)
    unfold Coupled.work z v
    ring
  unfold f en at bound
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,Wide.pair_zero station,
    zero_add,mul_zero,add_zero] at bound
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right bound (by positivity : 0 < m/100000000))


theorem cone : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε → ∀ s : ℝ, 0 < s →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • p) → Robust.good (k,m,E,R) := by
  obtain ⟨a,pa,slow⟩ := Profile.cone
  obtain ⟨b,pb,wide⟩ := Metric.eventually_nhds_iff.mp nearby
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro p close s hs k m E R hk hm he hr hp
  rcases le_total (k 10) (80*m) with small|big
  · exact slow p (lt_min_iff.mp close).1 s hs k m E R hk hm he hr hp small
  exact fast hk hm he hr hs hp (wide (lt_min_iff.mp close).2) big

#print axioms fast
#print axioms cone
end Cube
end
end GlobalEnvZ.Crossing.Net
