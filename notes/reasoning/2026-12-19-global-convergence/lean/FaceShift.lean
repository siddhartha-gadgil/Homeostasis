import FaceAxisRegion
import FaceWindow
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Topology
open Equal (rates)
noncomputable section
variable {b l I J E R m u : ℝ} {x : Species}

set_option maxHeartbeats 1000000 in
theorem Core.shift {r j g : ℝ} (p : Core (l*x 6) j g)
    (axis : Safe p.ball (-clear : X → X)) (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hr : 0 < r) (hr' : r ≤ 1) (ej : J = r*j) (eg : g = r*(b*x 4))
    (hu : 0 ≤ u) (test : 0 ≤ I+J+b*x 4-j-g+u) :
    ∃ q : Witness (rates b I J l), ∀ y : Species, 0 ≤ y →
      Safe q.ball (oriented true (rates b I J l) x y -
        u • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) := by
  have hp := Equal.pos hb hi hj hl
  have body := pull_body p.body (inv_pos.mpr hr)
  rw [inv_inv] at body
  refine ⟨witnessOfBody hp body,fun y hy => ?_⟩
  change Safe (adjust r ⁻¹' p.ball) (oriented true (rates b I J l) x y -
    u • ContinuousLinearMap.id ℝ X : X →L[ℝ] X)
  have q := Safe.add p.body.cv (p.q.scale hr.le) (p.u.scale (sub_nonneg.mpr hr'))
  have h := Safe.add p.body.cv (Safe.add p.body.cv
    (Safe.add p.body.cv p.base (p.u.scale test))
    (q.scale (mul_nonneg hb.le (hy 3)))) (p.h.scale (mul_nonneg hl.le (hy 0)))
  apply pull (Safe.add p.body.cv h (axis.scale hu))
  intro z
  change adjust r (frozen (rates b I J l) (l*x 6) (b*x 4) (b*y 3) (l*y 0) z - u • z) = _
  have ec (v : X) : clear v = vec (v 0) (v 1) (v 2) (v 3) (v 4) 0 := rfl
  rw [frozen_apply]
  ext i
  simp only [adjust_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [ec,ej,eg,B,Z,P,U,Q,H,vec,Nine.base,rates,K,update,
    -mul_eq_zero] <;> ring_nf!

theorem growing (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (tx : envzCons x = ![E,R]) (small : J ≤ 1/50) (hg : b*x 4 ≤ 1/50)
    (low : l*x 6 ≤ 3/4) (exit : (1-50*J)*(1/50-b*x 4) < m+I) :
    Chemical.Stable (rates b I J l) m E R x := by
  have hp := Equal.pos hb hi hj hl
  have gp := mul_pos hb (hx.1 4)
  have rs : 0 < 50*J := by positivity
  have rt : 50*J ≤ 1 := by linarith
  have gg := mul_le_of_le_one_left gp.le rt
  obtain ⟨p,axis⟩ := slow_axis ⟨(mul_pos hl (hx.1 6)).le,low⟩
    ⟨(mul_pos rs gp).le,gg.trans hg⟩
  let d := max 0 ((1-50*J)*(1/50-b*x 4)-I)
  have hd : d < m := max_lt hm (by linarith)
  have test : 0 ≤ I+J+b*x 4-1/50-50*J*(b*x 4)+d := by
    linarith only [show (1-50*J)*(1/50-b*x 4)-I ≤ d from le_max_right _ _]
  obtain ⟨q,safe⟩ := p.shift axis hb hi hj hl rs rt (by ring) rfl (le_max_left _ _) test
  have hat := attractor_shift q (reverse := true) safe hd hx tx
  have above : m = 0 → Growth.Y (rates b I J l) < R := fun hz => (hm.ne' hz).elim
  have hu := Critical.uniform hp hm.le he hr above x hat
  refine ⟨?_,hu,Critical.stable hp hm.le he hr above x hat hx tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

theorem slow_growth_exit (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x) (tx : envzCons x = ![E,R])
    (small : J ≤ 3/100) (exit : 1/50 ≤ m+I+J) :
    Chemical.Stable (rates b I J l) m E R x := by
  by_cases test : max 0 (1-50*J)*(1/50-b*x 4) ≤ I
  · exact (slow_window hb hi hj hl hm.le he hr hx tx (by linarith) (.inr small) test).1
  rcases le_total (3/4) (l*x 6) with high|low
  · exact (slow_high hb hi hj hl hm.le he hr hx tx small high).1
  have js : J < 1/50 := by
    by_contra! h
    rw [max_eq_left (by linarith : 1-50*J ≤ 0),zero_mul] at test
    exact test hi.le
  have gs : b*x 4 ≤ 1/50 := by
    by_contra! h
    exact test ((mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (sub_nonpos.mpr h.le)).trans hi.le)
  exact growing hb hi hj hl hm he hr hx tx js.le gs low (by
    linarith only [exit,mul_pos (show 0 < 1-50*J by linarith) (mul_pos hb (hx.1 4))])

#print axioms slow_growth_exit
#print axioms growing
end
end GlobalEnvZ.Priced.Face
