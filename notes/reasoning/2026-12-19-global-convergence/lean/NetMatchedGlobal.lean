import NetMatched
import NetShared
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def retune (k : Nine.Rates) (m i n : ℝ) :=
  matched k ((i+k 7+m)/(k 6+k 7+m)) ((n+k 10+m)/(k 9+k 10+m)) i n

theorem matched_global (hk : ∀ j, 0 < k j) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    (empty : Vertex a m b 0 0) (left : Vertex a m b R 0) (right : Vertex a m b 0 R)
    {i n : ℝ} (hi : 0 < i) (hn : 0 < n) :
    Growth.PositiveSteady (retune k m i n) m E R p ∧ Robust.good (retune k m i n,m,E,R) := by
  have pc := add_pos (add_pos (hk 6) (hk 7)) hm
  have ph := add_pos (add_pos (hk 9) (hk 10)) hm
  have ht := div_pos (add_pos (add_pos hi (hk 7)) hm) pc
  have hv := div_pos (add_pos (add_pos hn (hk 10)) hm) ph
  have c := (div_mul_cancel₀ (i+k 7+m) pc.ne').symm
  have h := (div_mul_cancel₀ (n+k 10+m) ph.ne').symm
  obtain ⟨pos,steady⟩ := matched_steady hk hp ht hv hi hn c h
  exact ⟨steady,joint pos hm he hr steady _ b (matched_vertex ht hv c h empty)
    (matched_vertex ht hv c h left) (matched_vertex ht hv c h right)⟩

theorem Shared.all_exits {i n : ℝ} (hi : 0 < i) (hn : 0 < n) :
    Growth.PositiveSteady (retune Shared.rates 1 i n) 1 3.49 500 Shared.state ∧
      Robust.good (retune Shared.rates 1 i n,1,3.49,500) := by
  have hk : ∀ j, 0 < Shared.rates j := by intro j; fin_cases j <;> norm_num [Shared.rates]
  exact matched_global hk (by norm_num) (by norm_num) (by norm_num) Shared.shared_global.1
    Shared.prices Shared.weights Shared.three.1 Shared.three.2.1 Shared.three.2.2.1 hi hn

#print axioms matched_global
#print axioms Shared.all_exits
end
end GlobalEnvZ.Crossing.Net
