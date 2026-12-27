import FaceTiles
import FaceQuarter
import FaceExtend
import FaceDose

namespace GlobalEnvZ.Priced.Face
open Nine Set LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

variable {m E R b J I l L : ℝ} {x : Species}

theorem low_output (hl : L ∈ Icc (0:ℝ) 1) (top : L ≤ 7/8) : CoverAt 50 L := by
  have five : Region 16 50 600 700 := by
    intro y hy j hj g hg
    exact tile5 y ⟨hy.1,hy.2.trans (by norm_num)⟩ j hj g hg
  have r := ((tile1.joinJ tile2).joinL (tile4.joinJ tile3)).joinL
    (five.joinJ (tile6.joinJ tile7))
  exact extend_at quarter r hl (by push_cast; linarith)

theorem slow_window (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x) (tx : envzCons x = ![E,R])
    (small : J ≤ 1) (out : l*x 6 ≤ 7/8 ∨ J ≤ 3/100)
    (test : max 0 (1-50*J)*(1/50-b*x 4) ≤ I) :
    Chemical.Stable (rates b I J l) m E R x ∧ Estimate (rates b I J l) m E R x := by
  rcases le_or_gt (l*x 6) (7/8) with low|high
  · have hs := sufficient (by norm_num : (1:ℝ) ≤ 50) (fun h => low_output h low)
      hb hi hj hl hm hx small test
    exact ⟨hs.stable hm he hr hx tx,hs.decay hx⟩
  exact slow_high hb hi hj hl hm he hr hx tx (out.resolve_left high.not_ge) (by linarith)

theorem slow_exit (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R) (small : J ≤ 3/100) (test : 1/50 ≤ J+I) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x ∧ Estimate (rates b I J l) m E R x := by
  have hp := Equal.pos hb hi hj hl
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧
      envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_exists (witnessOfBody hp (Equal.Weak.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp h he hr
      exact ⟨x,hx,Critical.equilibrium_totals h x hx.2⟩
  refine ⟨x,hx,tx,slow_window hb hi hj hl hm he hr hx tx (by linarith) (.inr small) ?_⟩
  have hg := mul_pos hb (hx.1 4)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hg.le) (le_max_left _ _))
  rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/50)]
  exact max_le (by linarith) (by linarith)

#print axioms low_output
#print axioms slow_window
#print axioms slow_exit
end
end GlobalEnvZ.Priced.Face
