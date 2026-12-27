import DualBox
import MovingGlobal
import EqualGlobal

namespace GlobalEnvZ.Priced.Dual
open Nine Flow Set Delivery LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open Equal (rates)
noncomputable section

variable {b I J l E R : ℝ} {x : Species}

theorem setpoint (hl : 0 < l) : Growth.Y (rates b I J l) = 1/l := by
  norm_num [Growth.Y,envzACRValue,rates]
  field_simp

theorem supports (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hx : Growth.PositiveSteady (rates b I J l) 0 E R x)
    (p : Control 1 J (b*x 4) I) : Supports (rates b I J l) x := by
  have hp := Equal.pos hb hi hj hl
  have hy : x 6 = Growth.Y (rates b I J l) := (closed_balances _ _ _ _ hp hx).1
  rw [setpoint hl] at hy
  have eq : l*x 6 = 1 := by rw [hy]; field_simp
  have q : Control (l*x 6) J (b*x 4) I := eq.symm ▸ p
  refine ⟨witnessOfBody hp q.body,fun y hv => ?_⟩
  have hn : Delivery.loss (l*x 6) = 0 := by simp [eq,Delivery.loss]
  change Safe q.ball (oriented true (rates b I J l) x y)
  simpa only [hn,zero_smul,sub_zero] using safeAt q hb hl y hv

theorem closed_of_square (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (he : 0 < E) (hr : 1/l < R)
    (square : ∀ G ∈ Icc (0:ℝ) 1, J ∈ Icc (0:ℝ) 1 → Nonempty (Control 1 J G I)) :
    ∃ x, Growth.PositiveSteady (rates b I J l) 0 E R x ∧ envzCons x = ![E,R] ∧
      x 6 = 1/l ∧ Chemical.Stable (rates b I J l) 0 E R x := by
  have hp := Equal.pos hb hi hj hl
  have hy : Growth.Y (rates b I J l) < R := by rwa [setpoint hl]
  have pr : 0 < R := lt_trans (by positivity) hr
  have out (z : Species) (h : Growth.PositiveSteady (rates b I J l) 0 E R z) :
      z 6 = 1/l := (closed_balances _ _ _ _ hp h).1.trans (setpoint hl)
  rcases le_total 1 J with fast|slow
  · obtain ⟨z,hz,tz,hs,_⟩ := Moving.every_transfer hb hi fast hl le_rfl he pr (fun _ => hy)
    exact ⟨z,hz,tz,out z hz,hs⟩
  obtain ⟨z,hz,tz⟩ := closed_exists
    (witnessOfBody hp (Equal.Weak.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he hy
  refine ⟨z,hz,tz,out z hz,?_⟩
  have hs : Supports (rates b I J l) z := by
    rcases le_total 1 (b*z 4) with high|low
    · exact Equal.supports hb hi hj hl le_rfl hz slow (.inr high)
    obtain ⟨p⟩ := square _ ⟨(mul_pos hb (hz.1 4)).le,low⟩ ⟨hj.le,slow⟩
    exact supports hb hi hj hl hz p
  exact hs.stable le_rfl he pr hz tz

#print axioms closed_of_square
end
end GlobalEnvZ.Priced.Dual
