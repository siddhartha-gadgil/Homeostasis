import NetCoupledRow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

open Profile
local notation "Obs" => C(pool 22 800,ℝ)

def pair (k : Nine.Rates) (m : ℝ) (L M : Lin) : Obs :=
  energy k m 22 800 sample (L+M) - energy k m 22 800 sample L - energy k m 22 800 sample M

theorem pair_zero {μ : Measure (pool 22 800)} [IsProbabilityMeasure μ]
    (st : Stationary k m μ) (L M : Lin) : avg μ (pair k m L M) = 0 := by
  simp only [pair,map_sub,energy_zero st,sub_zero]

set_option maxHeartbeats 2000000 in
theorem independent {A o D I N : ℝ} (hm : 0 < m) (ha : 0 < A) (ho : 0 < o)
    (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (budget : D+I+N ≤ 12*m) :
    Robust.good (build sample m A D I N o,m,22,800) := by
  let k := build sample m A D I N o
  have pos : ∀ j, 0 < sample j := by intro j; fin_cases j <;> norm_num [sample]
  have tx : envzCons sample = ![22,800] := by ext i; fin_cases i <;> norm_num [envzCons,sample]
  obtain ⟨hk,hp⟩ := realize pos tx hm ha hd hi hn ho
  rcases le_total o (80*m) with cap|cap
  · apply sample_global hk hm hp
    simpa [build] using cap
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm (show (0:ℝ)<22 by norm_num)
    (show (0:ℝ)<800 by norm_num)).mp bad
  have station : Stationary k m μ := st
  let P := dev 22 800 sample phos
  let q := blend (ratio A m)
  let en : Lin → Obs := energy k m 22 800 sample
  let f := (o/(A+m)) • en stock + q.a • en mid + q.d • en total +
    q.e • en (pick 5) + q.f • en (pick 7) + q.w • en phos +
    q.b • pair k m mid total + q.g • pair k m mid phos + q.h • pair k m total phos +
    q.t • pair k m mid (pick 7) + q.u • pair k m mid (pick 5) +
    q.v • pair k m total (pick 5) + q.n • pair k m total (pick 7) +
    q.s • pair k m (pick 5) (pick 7) +
    q.i • pair k m (pick 5) phos + q.j • pair k m (pick 7) phos + (m/100000) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := by
    apply below
    intro x
    let z := x.val-sample
    let v := velocity k m 22 800 x.val
    have a := row hm ha cap hd hi hn budget x.property
    dsimp only at a
    apply le_trans _ a
    apply le_of_eq
    simp only [f,en,pair,P,dev,energy,add_apply,sub_apply,
      smul_apply,mul_apply,ContinuousMap.coe_mk,
      smul_eq_mul]
    change _ = o/(A+m)*(stock z*stock v) +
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

theorem stable {A o : ℝ} (hm : 0 < m) (ha : 0 < A) (ho : 0 < o) :
    Robust.good (family m A o,m,22,800) :=
  independent hm ha ho hm hm hm (by linarith)

#print axioms independent
#print axioms stable
end Coupled
end
end GlobalEnvZ.Crossing.Net
