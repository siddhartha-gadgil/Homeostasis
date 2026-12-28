import NetSlowCoreBoundaryPeak
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

set_option maxHeartbeats 600000 in
theorem rows (b : Crossing.Params k) (tp : envzCons p = ![E,R]) (hp : Growth.PositiveSteady k m E R p)
    (hx : envzCons x = ![E,R]) (s : ℝ) :
    Crossing.Rows k m (k 5*x 4) (k 5*p 3) b (s • (x-p)) (s • velocity k m E R x) := by
  have eq := hx.trans (tp).symm
  have e : x 0+x 1+x 2+x 3+x 5+x 7 = p 0+p 1+p 2+p 3+p 5+p 7 := congrFun eq 0
  have r : x 4+x 5+x 6+x 7 = p 4+p 5+p 6+p 7 := congrFun eq 1
  have z : velocity k m E R p = 0 := funext hp.2
  rw [← sub_zero (velocity k m E R x),← z]
  apply Crossing.algebra
  all_goals simp only [T,D,V,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  · linear_combination s * e
  all_goals simp [velocity,envz_field]
  · ring
  · linear_combination s * k 5 * p 3 * r
  all_goals ring

theorem order (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (tp : envzCons p = ![E,R])
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S)
    (b : Crossing.Params k) (side : ∀ x ∈ S, 0 ≤ s*(x 7-p 7)) :
    ∀ x ∈ S, ∀ i, coord b i (s • (x-p)) ≤ 0 := by
  obtain ⟨x,hx,i,mx,_⟩ := highest h b s p
  have e : coord b i (s • (x-p)) ≤ 0 := by
    by_contra! pos
    have l := strict_top hk hm (mul_nonneg (hk 5).le (h.nn _ hx 4))
      (mul_pos (hk 5) (hp.1 3)) (rows b tp hp (h.totals _ hx) s) (side x hx) pos
      (mx x hx) (fun j eq => at_top h (coord_test b j) hx
        (fun u hu => (mx u hu j).trans_eq eq.symm)) i
    exact lt_irrefl _ l
  exact fun y hy j => (mx y hy j).trans e

theorem contact (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (tp : envzCons p = ![E,R]) (hp : Growth.PositiveSteady k m E R p)
    (h : Support k m E R S) (hs : s ≠ 0) (side : ∀ x ∈ S, 0 ≤ s*(x 7-p 7))
    (hx : x ∈ S) (v : V (s • (x-p)) = 0) : x = p := by
  obtain ⟨b⟩ := Crossing.params hk
  let y := s • (x-p)
  let f := s • velocity k m E R x
  have top (i : Fin 5) (e : coord b i y = 0) : coord b i f = 0 :=
    at_top h (coord_test b i) hx (fun u hu => (order hk hm tp hp h b side _ hu i).trans_eq e.symm)
  have r := rows b tp hp (h.totals _ hx) s
  change Crossing.Rows _ _ _ _ _ y f at r
  change V y = 0 at v
  have vf : V f = 0 := top 0 v
  have dn : D y ≤ 0 := order hk hm tp hp h b side _ hx 1
  have hn : 0 ≤ y 7 := side x hx
  have d : D y = 0 := by
    have e := r.v
    rw [vf,v,sub_zero,mul_zero,sub_zero] at e
    exact le_antisymm dn (nonneg_of_mul_nonneg_right (by
      linarith only [e,mul_nonneg (hk 10).le hn] : 0 ≤ k 7 * D y) (hk 7))
  have z : y 7 = 0 := by
    have e := r.v
    rw [vf,d,v] at e
    exact (mul_eq_zero.mp (show k 10*y 7 = 0 by linarith only [e])).resolve_left (hk 10).ne'
  have m0 : envzCons y = 0 := by
    simp [y,map_smul,map_sub,h.totals _ hx,tp]
  have m1 : y 0+y 1+y 2+y 3+y 5+y 7 = 0 := congrFun m0 0
  have m2 : y 4+y 5+y 6+y 7 = 0 := congrFun m0 1
  have t4 : y 4 = 0 := by unfold D V at d; linarith only [d,m2]
  have g : 0 < k 5*x 4 := by
    have e : x 4 = p 4 := sub_eq_zero.mp ((mul_eq_zero.mp (show s*(x 4-p 4) = 0 from t4)).resolve_left hs)
    rw [e]; exact mul_pos (hk 5) (hp.1 _)
  have t : T y = 0 := by
    have e := r.d
    rw [show D f = 0 from top 1 d,d,v,z] at e
    exact (mul_eq_zero.mp (show k 5*x 4*T y = 0 by linarith only [e])).resolve_left g.ne'
  have u : Z b.q y = 0 := by
    have e := r.t
    rw [show T f = 0 from top 2 t,t,z] at e
    exact (mul_eq_zero.mp (show (k 3+k 4)*Z b.q y = 0 by linarith only [e])).resolve_left
      (add_pos (hk 3) (hk 4)).ne'
  have w : Crossing.W b.q b.a y = 0 := by
    have e := r.z
    rw [show Z b.q f = 0 from top 3 u,u,t,z,v] at e
    exact (mul_eq_zero.mp (show k 1*Crossing.W b.q b.a y = 0 by linarith only [e])).resolve_left (hk 1).ne'
  have t2 := (mul_eq_zero.mp (show b.q*y 2 = 0 by unfold Z at u; linarith only [u,t])).resolve_left b.qp.ne'
  have t0 := (mul_eq_zero.mp (show b.a*y 0 = 0 by unfold Crossing.W at w; rw [z] at w; linarith only [u,w])).resolve_left b.ap.ne'
  have all : y = 0 := by
    unfold T D V at t
    unfold D V at d
    unfold V at v
    funext i
    fin_cases i <;> norm_num <;> linarith only [m1,t0,t2,t4,z,t,d,v]
  exact sub_eq_zero.mp ((smul_eq_zero.mp all).resolve_left hs)

#print axioms order
#print axioms contact
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
