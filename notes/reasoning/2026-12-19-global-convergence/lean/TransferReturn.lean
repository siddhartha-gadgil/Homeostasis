import MovingGlobal
import EqualGlobal

namespace GlobalEnvZ.Priced.Equal
open Nine Flow Set LeanTheory.CRN.Design Delivery
open Regulator (driven driven_eq drivenMap)
noncomputable section

variable {b I J l E R m : ℝ} {x : Species}

set_option maxHeartbeats 1000000 in
theorem return_supports (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (hj' : J ≤ 1) (test : (1-J)*(1-b*x 4) ≤ I) :
    Supports (rates b I J l) x := by
  by_cases big : 1 ≤ b*x 4
  · exact supports hb hi hj hl hm hx hj' (.inr big)
  have hp := pos hb hi hj hl
  have hL : l*x 6 ∈ Icc (0:ℝ) 1 := by
    refine ⟨(mul_pos hl (hx.1 6)).le,?_⟩
    have hc := capture hp hm hx hj' (by norm_num [rates])
    norm_num [rates,cap] at hc
    exact hc
  have ht : J*(b*x 4) ∈ Icc (0:ℝ) 1 :=
    ⟨(mul_pos hj (mul_pos hb (hx.1 4))).le,
     by simpa using mul_le_mul hj' (le_of_not_ge big) (mul_pos hb (hx.1 4)).le zero_le_one⟩
  have body := Weak.cert.body hL
  have pb := pull_body body (inv_pos.mpr hj)
  rw [inv_inv] at pb
  refine ⟨witnessOfBody hp pb,?_⟩
  intro y hy
  have pv := mul_nonneg hb.le (hy 3)
  have a := (Weak.cert.reset hL 0 (by norm_num)).scale (mul_nonneg hj.le pv)
  have u := (Weak.cert.reset hL 1 (by norm_num)).scale
    (add_nonneg (sub_nonneg.mpr test) (mul_nonneg (sub_nonneg.mpr hj') pv))
  have d := (Weak.cert.reset hL 2 (by norm_num)).scale (mul_nonneg hl.le (hy 0))
  apply pull (T := adjust J) (Safe.add body.cv
    (Safe.add body.cv (Safe.add body.cv (Weak.cert.safe_step hL ht) a) u) d)
  intro z
  have ec (v : X) : clear v = vec (v 0) (v 1) (v 2) (v 3) (v 4) 0 := rfl
  have ep (v : X) (i : Fin 3) : projection i v = update i v := rfl
  change adjust J (drivenMap (rates b I J l) (l*x 6) (b*x 4) z +
    (b*y 3) • (projection 1 z-z) + (l*y 0) • (projection 2 z-z)) = _
  ext i
  fin_cases i <;> simp [adjust_apply,op,step,basic,driven_eq,driven,rates,K,ec,ep,update,vec,
    -mul_eq_zero] <;> ring!

theorem return_totals (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : max 0 (1-J) * (1-max 0 (b*(R-E-1/l))) ≤ I) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x := by
  rcases le_total 1 J with fast|slow
  · obtain ⟨x,hx,tx,hs,_⟩ := Moving.every_transfer hb hi fast hl hm he hr hy
    exact ⟨x,hx,tx,hs⟩
  have hp := pos hb hi hj hl
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧
      envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_exists (witnessOfBody hp (Weak.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp h he hr
      exact ⟨x,hx,Critical.equilibrium_totals h x hx.2⟩
  have hc := capture hp hm hx slow (by norm_num [rates])
  norm_num [rates,cap] at hc
  have ly : x 6 ≤ 1/l := (le_div_iff₀' hl).mpr hc
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  simp [envzCons] at t0 t1
  have low : max 0 (b*(R-E-1/l)) ≤ b*x 4 := max_le (mul_pos hb (hx.1 4)).le
    (mul_le_mul_of_nonneg_left (by
      linarith only [t0,t1,ly,hx.1 0,hx.1 1,hx.1 2,hx.1 3]) hb.le)
  rw [max_eq_right (sub_nonneg.mpr slow)] at test
  have h := return_supports hb hi hj hl hm hx slow
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left low 1) (sub_nonneg.mpr slow)).trans test)
  exact ⟨x,hx,tx,h.stable hm he hr hx tx⟩

theorem fast_exit (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (exit : 1 ≤ I+J) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x := by
  apply return_totals hb hi hj hl hm he hr hy
  have h : max 0 (1-J) ≤ I := max_le hi.le (by linarith)
  exact (mul_le_of_le_one_right (le_max_left _ _)
    (sub_le_self _ (le_max_left _ _))).trans h

#print axioms fast_exit
#print axioms return_supports
#print axioms return_totals
end
end GlobalEnvZ.Priced.Equal
