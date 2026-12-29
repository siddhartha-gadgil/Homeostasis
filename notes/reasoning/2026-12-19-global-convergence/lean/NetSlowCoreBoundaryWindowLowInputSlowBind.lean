import NetSlowCoreBoundaryWindowLowInputTurnover
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

theorem slow_bind {r T : ℝ} (rp : 0 < r) (ru : r ≤ 1) (tu : 1 ≤ T) :
    ∃ q : ℝ, 0 < q ∧ ∀ {k : Nine.Rates} {E R m : ℝ},
    (∀ i, 0 < k i) → 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
    k 1/k 0 ∈ Icc r T → k 9/k 10 ∈ Icc r T →
    input k ≤ q*min (k 0) (k 10) → k 5*(R+E) ≤ q*(k 6+k 7) →
    share k*k 5*E ≤ q*(drive k+m) → Cut.ClassGlobal k m E R := by
  obtain ⟨σ,δ,η,q,c⟩ := rare_cut rp T
  refine ⟨q,c.pq,?_⟩
  intro k E R m hk he hr hm hy ab no low bind cost
  have a := hk 0
  have o := hk 10
  have e := c.pη
  have p := c.pσ
  have b := c.pq
  have al := (le_div_iff₀ a).mp ab.1
  have au := (div_le_iff₀ a).mp ab.2
  have nl := (le_div_iff₀ o).mp no.1
  have nu := (div_le_iff₀ o).mp no.2
  have la := low.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) b.le)
  have lo := low.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) b.le)
  have qe : q ≤ η/2 := by linarith only [c.hq3,mul_le_mul_of_nonneg_left ru e.le]
  have qe' : q ≤ η := by linarith
  have qs : 200*q ≤ σ*η := by
    linarith only [c.hq0,mul_le_mul_of_nonneg_left ru (mul_pos p e).le]
  apply rare_global (σ:=σ) (δ:=δ) hk hm he hr hy e _ (lo.trans (mul_le_mul_of_nonneg_right qe o.le))
  refine ⟨⟨c.pδ,c.hδ0.le,?_,c.hη1,?_,?_⟩,p,c.hη0.le,c.hσ0.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply le_trans _ c.hδ1.le
    have tp := lt_of_lt_of_le one_pos tu
    have dp := c.pδ
    have u : T ≤ T/r := (le_div_iff₀ rp).mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (ab.2.trans u) _) dp.le
  · linarith only [la,mul_le_mul_of_nonneg_right qs a.le]
  · linarith only [lo,mul_le_mul_of_nonneg_right qs o.le]
  · linarith only [mul_le_mul_of_nonneg_right c.hσ1.le a.le,
      mul_le_mul_of_nonneg_left au p.le,mul_le_mul_of_nonneg_right ru a.le]
  · exact Or.inr (cost.trans (mul_le_mul_of_nonneg_right qe'
      (add_pos_of_pos_of_nonneg (drive_bounds hk).1 hm).le))
  · exact bind.trans (mul_le_mul_of_nonneg_right qe' (add_pos (hk 6) (hk 7)).le)
  · unfold Margin
    have h : 4000*(2*σ)*(k 9+3*k 10) ≤ r*k 10 := by
      linarith only [mul_le_mul_of_nonneg_right c.hσ2.le o.le,
        mul_le_mul_of_nonneg_left nu p.le,
        mul_le_mul_of_nonneg_left (show k 10 ≤ T*k 10 by nlinarith) p.le]
    exact le_min (h.trans nl) (h.trans (by nlinarith))
  · exact la.trans (mul_le_mul_of_nonneg_right qe' a.le)
  · linarith only [la,al,mul_le_mul_of_nonneg_right c.hq5.le a.le]
  · linarith only [mul_le_mul_of_nonneg_right lo a.le,
      mul_le_mul_of_nonneg_right c.hq7.le (mul_pos a o).le,
      mul_le_mul_of_nonneg_right al (mul_pos e o).le]
  linarith only [la,mul_le_mul_of_nonneg_right c.hq7.le a.le,
    mul_le_mul_of_nonneg_left al e.le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.slow_bind
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
