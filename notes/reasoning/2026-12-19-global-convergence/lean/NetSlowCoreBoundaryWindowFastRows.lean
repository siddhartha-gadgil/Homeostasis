import NetSlowCoreBoundaryWindowFastCost
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Fast
variable {q : ℝ}

set_option maxHeartbeats 1600000 in
theorem costs (h : Regime k E R q) (hm : 0 ≤ m)
    (sr : 19*E/20 ≤ v 4) (sa : 4*θ k m*E/5 ≤ v 0)
    (p y : ℝ) (cp : p ≤ 3*E/20) (cy : y ≤ 11*E/10) (i : Fin 6) :
    cost k m (k 5*v 4) (k 5*p) (k 8*v 0) (k 8*y) (weight (θ k m)) i < 0 := by
  obtain ⟨pt,lt,eq⟩ := fraction h hm
  set t := θ k m
  fin_cases i <;> norm_num [cost,weight]
  · linarith only [h.off,h.phos,h.binding,hm,h.scale,
      mul_le_mul_of_nonneg_left sr (h.pos 5).le,mul_le_mul_of_nonneg_left cp (h.pos 5).le]
  · linarith only [h.transfer,h.phos,hm,h.scale]
  · linarith only [eq,h.phos,mul_le_mul_of_nonneg_right h.adp (sub_nonneg.mpr lt),
      mul_le_mul_of_nonneg_right h.hydro pt.le,mul_nonneg hm (sub_nonneg.mpr lt),
      hm,mul_pos pt h.scale]
  · simpa [cost,weight] using contact h hm sa y cy
  · linarith only [eq,h.release,h.adp,mul_pos (h.pos 0) pt,h.scale]
  linarith only [h.select,mul_le_mul_of_nonneg_left lt (h.pos 2).le,h.pos 2,hm]

theorem feasible (h : Regime k E R q) (hm : 0 ≤ m) :
    ∀ i, 0 < weight (θ k m) i := by
  intro i
  obtain ⟨pt,lt,_⟩ := fraction h hm
  fin_cases i <;> norm_num [weight] <;> linarith

end Fast

end Window
end Rim
#print axioms Rim.Window.Fast.costs
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
