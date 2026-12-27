import NetCubeExcessCone
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

theorem realize_ratio {m A D I N O t : ℝ} (hm : 0 < m) (ha : 0 < A) (hd : 0 < D)
    (hi : 0 < I) (hn : 0 < N) (ho : 0 < O) (ht : 22/800 ≤ t) :
    let p : Species := ![1,2,5,800*t-12,597,3,199,1]
    let k := build p m A D I N O
    (∀ j, 0 < k j) ∧ Growth.PositiveSteady k m (800*t) 800 p ∧
    V p/800 = 1/4 ∧ Robust.good (k,m,800*t,800) := by
  intro p k
  have hb : 10 ≤ 800*t-12 := by linarith
  have pp : ∀ j, 0 < p j := by
    intro j; fin_cases j <;> norm_num [p]
    linarith
  have tx : envzCons p = ![800*t,800] := by
    ext j; fin_cases j <;> norm_num [envzCons,p]
    ring
  obtain ⟨hk,hp⟩ := Profile.realize pp tx hm ha hd hi hn ho
  refine ⟨hk,hp,by norm_num [V,p],?_⟩
  exact explicit_ray hb hk hm (by linarith) (by norm_num) (show (0:ℝ)<1 by norm_num)
    (by rw [one_smul]; exact hp)

#print axioms realize_ratio
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
