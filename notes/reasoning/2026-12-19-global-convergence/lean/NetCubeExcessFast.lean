import NetCubeExcessRow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

local notation "Obs" => C(pool E R,ℝ)
set_option maxHeartbeats 3000000 in
theorem fast {b : ℝ} (pp : ∀ j, 0 < p j) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • raise p b)) (h : box p) (hc : Cube.box p)
    (cap : 80*m ≤ k 10) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R (s • raise p b) phos
  let q := storage p k m b
  let en : Lin → Obs := energy k m E R (s • raise p b)
  let f := (k 10/(k 0+m)) • en stock + q.a • en mid + q.d • en total +
    q.e • en (pick 5) + q.f • en (pick 7) + q.w • en phos +
    q.b • Wide.pair k m s (raise p b) mid total + q.g • Wide.pair k m s (raise p b) mid phos + q.h • Wide.pair k m s (raise p b) total phos +
    q.t • Wide.pair k m s (raise p b) mid (pick 7) + q.u • Wide.pair k m s (raise p b) mid (pick 5) +
    q.v • Wide.pair k m s (raise p b) total (pick 5) + q.n • Wide.pair k m s (raise p b) total (pick 7) +
    q.s • Wide.pair k m s (raise p b) (pick 5) (pick 7) +
    q.i • Wide.pair k m s (raise p b) (pick 5) phos + q.j • Wide.pair k m s (raise p b) (pick 7) phos + (m/100000000) • (P*P)
  have bound : avg μ f ≤ avg μ 0 := by
    apply below
    intro x
    let z := x.val-(s • raise p b)
    let v := velocity k m E R x.val
    have a := row pp hb hk hm hs hp h hc cap x.property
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



#print axioms fast
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
