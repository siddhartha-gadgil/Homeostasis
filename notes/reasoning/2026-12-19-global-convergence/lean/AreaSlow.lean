import AreaNormalized
import AreaGlobal
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


/-- The six-minimum bound supplies the area test at arbitrary totals. -/
theorem slow_global (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1/50) (small : m ≤ 1/50)
    {p : Species} (hx : Growth.PositiveSteady (rates b I J l) m E R p) :
    Chemical.Stable (rates b I J l) m E R p := by
  apply area_global (rate_pos hb hi hj hl) hm he hr hx
  intro S hs x hx'
  have support := of_core hs ⟨x,hx'⟩
  exact controls hb.le hi.le ⟨hj.le,by linarith⟩ hl.le x x (support.nn x hx')
    (support.nn x hx') (support.slow_peak hb hi hj hl hm he slow small x hx')

#print axioms slow_global
end
end GlobalEnvZ.Area
