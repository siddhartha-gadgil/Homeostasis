import FaceGrowth
namespace GlobalEnvZ.Priced.Face
open Nine LeanTheory.CRN.Design
open Equal (rates)
noncomputable section
variable {b I J l E R m : ℝ} {x : Species}

/-- Necessary inequalities for failure in the slow-delivery range. -/
theorem slow_gap (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (small : J ≤ 3/100) (bad : ¬ Chemical.Stable (rates b I J l) m E R x) :
    l*x 6 < 3/4 ∧ m+I+J < 1/50 ∧ b*x 4 < 1/50 ∧
      m+I ≤ (1-50*J)*(1/50-b*x 4) := by
  have tx := Critical.equilibrium_totals hm x hx.2
  have low : l*x 6 < 3/4 := lt_of_not_ge fun h =>
    bad (slow_high hb hi hj hl hm.le he hr hx tx small h).1
  have gap : m+I+J < 1/50 := lt_of_not_ge fun h =>
    bad (slow_growth_exit hb hi hj hl hm he hr hx tx small h)
  have gs : b*x 4 < 1/50 := by
    by_contra! h
    exact bad (slow_window hb hi hj hl hm.le he hr hx tx (by linarith) (.inr small)
      ((mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (sub_nonpos.mpr h)).trans hi.le)).1
  exact ⟨low,gap,gs,le_of_not_gt fun h => bad
    (growing hb hi hj hl hm he hr hx tx (by linarith) gs.le low.le h)⟩

/-- Once the large-delivery norm cover is available the same inequalities
hold for any failure at positive growth. -/
theorem gap (cover : Cover 50) (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (bad : ¬ Chemical.Stable (rates b I J l) m E R x) :
    l*x 6 < 3/4 ∧ m+I+J < 1/50 ∧ b*x 4 < 1/50 ∧
      m+I ≤ (1-50*J)*(1/50-b*x 4) := by
  apply slow_gap hb hi hj hl hm he hr hx _ bad
  by_contra! large
  obtain ⟨y,hy,_,hs⟩ := one_rate (by norm_num) cover hb hi hj hl hm.le he hr
    (fun h => (hm.ne' h).elim) (le_max_of_le_left (by linarith))
  apply bad
  rwa [(Growth.unique_equilibrium (Equal.pos hb hi hj hl) hm he hr).unique hx hy]

#print axioms slow_gap
#print axioms gap
end
end GlobalEnvZ.Priced.Face
