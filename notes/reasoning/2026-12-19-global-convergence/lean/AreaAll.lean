import AreaSlow
import FaceGrowth
import DualGlobal
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


/-- Slow delivery at arbitrary positive totals and positive growth.
There is no lower bound on association or dissociation. -/
theorem all_growth (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1/50) :
    ∃! p, Growth.PositiveSteady (rates b I J l) m E R p ∧
      Chemical.Stable (rates b I J l) m E R p := by
  obtain ⟨p,hp,hu⟩ := Growth.unique_equilibrium (rate_pos hb hi hj hl) hm he hr
  refine ⟨p,⟨hp,?_⟩,fun _ h => hu _ h.1⟩
  rcases le_total m (1/50) with small|fast
  · exact slow_global hb hi hj hl hm he hr slow small hp
  obtain ⟨x,hx,_,stable⟩ := Priced.Face.one_fiftieth hb hi hj hl fast he hr
  rwa [hu x hx] at stable

/-- The closed case uses the fixed totals and excludes the fully
phosphorylated boundary. The threshold condition is only needed there. -/
theorem slow_delivery (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1/50)
    (closed : m = 0 → 1/l < R) :
    ∃ p, Growth.PositiveSteady (rates b I J l) m E R p ∧ envzCons p = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R p := by
  rcases hm.eq_or_lt with e|e
  · subst m
    obtain ⟨p,hp,tx,_,stable⟩ := Priced.Dual.closed_transfer hb hi hj hl he (closed rfl)
    exact ⟨p,hp,tx,stable⟩
  obtain ⟨p,hp,stable⟩ := (all_growth hb hi hj hl e he hr slow).exists
  exact ⟨p,hp,Critical.equilibrium_totals e p hp.2,stable⟩

#print axioms all_growth
#print axioms slow_delivery
end
end GlobalEnvZ.Area
