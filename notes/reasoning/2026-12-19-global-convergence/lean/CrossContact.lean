import CrossOrder
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


theorem contact (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (h : Support k m E R S) (hs : s ≠ 0) (side : ∀ x ∈ S, 0 ≤ s*(x 7-p 7))
    (hx : x ∈ S) (v : V (s • (x-p)) = 0) : x = p := by
  obtain ⟨b⟩ := params hk
  let y := s • (x-p)
  let f := s • velocity k m E R x
  have top (i : Fin 5) (e : coord b i y = 0) : coord b i f = 0 :=
    at_top h (coord_test b i) hx (fun u hu => (order hk hm hp h b side _ hu i).trans_eq e.symm)
  have r := rows b hm hp (h.totals _ hx) s
  change Rows _ _ _ _ _ y f at r
  change V y = 0 at v
  have vf : V f = 0 := top 0 v
  have dn : D y ≤ 0 := order hk hm hp h b side _ hx 1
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
    simp [y,map_smul,map_sub,h.totals _ hx,Critical.equilibrium_totals hm p hp.2]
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
  have w : W b.q b.a y = 0 := by
    have e := r.z
    rw [show Z b.q f = 0 from top 3 u,u,t,z,v] at e
    exact (mul_eq_zero.mp (show k 1*W b.q b.a y = 0 by linarith only [e])).resolve_left (hk 1).ne'
  have t2 := (mul_eq_zero.mp (show b.q*y 2 = 0 by unfold Z at u; linarith only [u,t])).resolve_left b.qp.ne'
  have t0 := (mul_eq_zero.mp (show b.a*y 0 = 0 by unfold W at w; rw [z] at w; linarith only [u,w])).resolve_left b.ap.ne'
  have all : y = 0 := by
    unfold T D V at t
    unfold D V at d
    unfold V at v
    funext i
    fin_cases i <;> norm_num <;> linarith only [m1,t0,t2,t4,z,t,d,v]
  exact sub_eq_zero.mp ((smul_eq_zero.mp all).resolve_left hs)

#print axioms contact
end
end GlobalEnvZ.Crossing
