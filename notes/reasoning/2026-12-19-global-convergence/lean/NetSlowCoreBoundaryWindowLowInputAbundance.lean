import NetSlowCoreBoundaryWindowLowInputScarce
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

variable {r T : ℝ}

theorem range_weaken (h : RangeData k r R r T) (a : s ≤ r)
    (lo : s ≤ E) (hi : E ≤ T) : RangeData k E R s T := by
  have relax {x : ℝ} (b : x ∈ Icc r T) : x ∈ Icc s T := ⟨a.trans b.1,b.2⟩
  exact ⟨⟨lo,hi⟩,relax h.reg,by linarith only [a,h.gap],relax h.adp,relax h.back,
    h.offRate,relax h.transfer,relax h.release,relax h.hydro⟩

theorem sensor_uniform (rp : 0 < r) :
    ∃ q > 0, ∀ (k : Nine.Rates) E R, (∀ i, 0 < k i) → RangeData k r R r T →
      0 < E → E ≤ T → input k ≤ q → input k ≤ q*k 5 →
      ∀ m, 0 ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨ε,η,σ,L,U,s,q,c⟩ := cutoffs (T:=T) rp
  obtain ⟨a,ap,h⟩ := uniform_supply (T:=T) (lt_min rp c.pU)
  refine ⟨min q a,lt_min c.pq ap,?_⟩
  intro k E R hk z he et low rel m hm
  obtain ⟨lq,la⟩ := le_min_iff.mp low
  rw [min_mul_of_nonneg _ _ (hk 5).le] at rel
  obtain ⟨rq,ra⟩ := le_min_iff.mp rel
  rcases le_total E U with tiny|large
  · exact scarce_global hk hm he z.gap rp c.pε c.hε0.le c.pη tiny
      (uniform_limits hk rp z c lq rq)
  exact h k E R hk (range_weaken z (min_le_left _ _) ((min_le_right _ _).trans large) et)
    la ra m hm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.sensor_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
