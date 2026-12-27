import CrossPeak
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


theorem top_nonpos (hk : ∀ i, 0 < k i) (hm : 0 < m) {g j : ℝ} (hg : 0 ≤ g) (hj : 0 ≤ j)
    {b : Params k} {y f : Species} (r : Rows k m g j b y f) (h : 0 ≤ y 7)
    (i : Fin 5) (mx : ∀ l, coord b l y ≤ coord b i y) (z : coord b i f = 0) :
    coord b i y ≤ 0 := by
  have l : b.q ≤ 1 := by
    apply le_of_mul_le_mul_right _ (add_pos (hk 3) (hk 4))
    rw [b.qt,one_mul]; exact le_add_of_nonneg_left (hk 3).le
  have n := mul_nonneg (hk 10).le h
  have a : V y ≤ coord b i y := mx 0
  have d : D y ≤ coord b i y := mx 1
  have t : T y ≤ coord b i y := mx 2
  have u : Z b.q y ≤ coord b i y := mx 3
  have w : W b.q b.a y ≤ coord b i y := mx 4
  by_contra! pos
  have loss := mul_pos hm pos
  have edge {x c : ℝ} (hc : 0 ≤ c) (hx : x ≤ coord b i y) :
      c*(x-coord b i y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hx)
  fin_cases i
  · exact (show V f < 0 by linarith! only [r.v,n,loss,edge (hk 7).le d]).ne z
  · exact (show D f < 0 by linarith! only [r.d,n,loss,edge hg t,edge (hk 6).le a,mul_nonneg hj pos.le]).ne z
  · exact (show T f < 0 by linarith! only [r.t,n,loss,edge (add_pos (hk 3) (hk 4)).le u]).ne z
  · exact (show Z b.q f < 0 by linarith! only [r.z,n,loss,edge (hk 1).le w,edge (mul_nonneg (hk 2).le (sub_nonneg.mpr l)) t,edge (mul_pos b.qp (hk 2)).le a]).ne z
  · exact (show W b.q b.a f < 0 by linarith! only [r.w,loss,edge (hk 0).le u,mul_nonneg (add_pos (hk 10) (mul_pos b.ap (hk 0))).le h]).ne z

theorem order (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (h : Support k m E R S) (b : Params k) (side : ∀ x ∈ S, 0 ≤ s*(x 7-p 7)) :
    ∀ x ∈ S, ∀ i, coord b i (s • (x-p)) ≤ 0 := by
  obtain ⟨x,hx,i,mx,z⟩ := highest h b s p
  have a := top_nonpos hk hm (mul_nonneg (hk 5).le (h.nn _ hx 4))
    (mul_pos (hk 5) (hp.1 3)).le (rows b hm hp (h.totals _ hx) s) (side x hx) i (mx x hx) z
  exact fun y hy j => (mx y hy j).trans a

#print axioms order
end
end GlobalEnvZ.Crossing
