import NetCoupledScale
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile


local notation "Obs" => C(pool E R,ℝ)

def pair (k : Nine.Rates) (m : ℝ) (s : ℝ) (p : Species) (L M : Lin) : Obs :=
  energy k m E R (s • p) (L+M) - energy k m E R (s • p) L - energy k m E R (s • p) M

theorem pair_zero
    (st : Stationary k m μ) (L M : Lin) : avg μ (pair k m s p L M) = 0 := by
  simp only [pair,map_sub,energy_zero st,sub_zero]

set_option maxHeartbeats 2000000 in
theorem fast (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • p)) (h : bundle p)
    (cap : 80*m ≤ k 10) (budget : k 3+k 6+k 9 ≤ 12*m) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R (s • p) phos
  let q := tune p (adp k m)
  let en : Lin → Obs := energy k m E R (s • p)
  let f := (k 10/(k 0+m)) • en stock + q.a • en mid + q.d • en total +
    q.e • en (pick 5) + q.f • en (pick 7) + q.w • en phos +
    q.b • pair k m s p mid total + q.g • pair k m s p mid phos + q.h • pair k m s p total phos +
    q.t • pair k m s p mid (pick 7) + q.u • pair k m s p mid (pick 5) +
    q.v • pair k m s p total (pick 5) + q.n • pair k m s p total (pick 7) +
    q.s • pair k m s p (pick 5) (pick 7) +
    q.i • pair k m s p (pick 5) phos + q.j • pair k m s p (pick 7) phos + (m/100000) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := by
    apply below
    intro x
    let z := x.val-(s • p)
    let v := velocity k m E R x.val
    have a := row hk hm hs hp h cap budget x.property
    dsimp only at a
    apply le_trans _ a
    apply le_of_eq
    simp only [f,en,pair,P,dev,energy,add_apply,sub_apply,
      smul_apply,mul_apply,ContinuousMap.coe_mk,
      smul_eq_mul]
    change _ = k 10/(k 0+m)*(stock z*stock v) +
      work q (mid z) (total z) (pick 5 z) (pick 7 z) (phos z) (mid v) (total v) (pick 5 v) (pick 7 v) (phos v) +
        m/100000*(phos z*phos z)
    unfold work z v
    ring
  unfold f en at bound
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,pair_zero station,
    zero_add,mul_zero,add_zero] at bound
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right bound (by positivity : 0 < m/100000))


theorem cone : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Species), dist p sample < ε → ∀ s : ℝ, 0 < s →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m → 0 < E → 0 < R →
    Growth.PositiveSteady k m E R (s • p) →
    (k 10 ≤ 80*m ∨ k 3+k 6+k 9 ≤ 12*m) → Robust.good (k,m,E,R) := by
  obtain ⟨a,pa,slow⟩ := Profile.cone
  obtain ⟨b,pb,wide⟩ := Metric.eventually_nhds_iff.mp nearby
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro p close s hs k m E R hk hm he hr hp case
  rcases le_total (k 10) (80*m) with small|big
  · exact slow p (lt_min_iff.mp close).1 s hs k m E R hk hm he hr hp small
  rcases case with small|budget
  · exact slow p (lt_min_iff.mp close).1 s hs k m E R hk hm he hr hp small
  exact fast hk hm he hr hs hp (wide (lt_min_iff.mp close).2) big budget

#print axioms fast
#print axioms cone
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
