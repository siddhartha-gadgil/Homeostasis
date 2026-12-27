import FaceTiles
import FaceQuarter
import FaceExtend
import FaceGrowth
import FaceBands

namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

open Equal (rates)
open LeanTheory.CRN.Design
variable {m E R b I l : ℝ}

theorem fiftieth : Cover 50 :=
  extend quarter (Region.merge tile1 tile2 tile3 tile4 tile5 tile6 tile7 band1 band2 band3 tiny)

theorem fiftieth_totals (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : max 0 (1-50*J) * (1/50-max 0 (b*(R-E-1/l))) ≤ I) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x :=
  totals (by norm_num : (1:ℝ) ≤ 50) fiftieth hb hi hj hl hm he hr hy test

theorem fiftieth_exit (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : 1/50 ≤ max (J+I) (b*(R-E-1/l))) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x :=
  one_rate (by norm_num : (1:ℝ) ≤ 50) fiftieth hb hi hj hl hm he hr hy test

theorem effective_exit (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (exit : 1/50 ≤ m+I+J) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x := by
  rcases le_total (1/50) J with fast|slow
  · exact fiftieth_exit hb hi hj hl hm.le he hr (fun h => (hm.ne' h).elim)
      (le_max_of_le_left (by linarith))
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists (Equal.pos hb hi hj hl) hm he hr
  have tx := Critical.equilibrium_totals hm x hx.2
  exact ⟨x,hx,tx,slow_growth_exit hb hi hj hl hm he hr hx tx (by linarith) exit⟩

#print axioms effective_exit
#print axioms fiftieth
#print axioms fiftieth_totals
#print axioms fiftieth_exit
end
end GlobalEnvZ.Priced.Face
