import NetFastGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fast
variable {v : ℝ}

set_option maxHeartbeats 1200000 in
theorem excluded (pv : 0 < v) (hv : v ≤ 0.05) (w : Weights) :
    ¬ (Vertex (prices v v pv) 1 w 0 0 ∧ Vertex (prices v v pv) 1 w 500 0) := by
  rintro ⟨a,b⟩
  have y := a 0 1 0 0 0
  have u := a 0 0 1 0 0
  have i := a 0 1 1 2 0
  have j := b 0 0 1 (-0.5) 0
  norm_num [loss,Prices.first,Prices.last,prices,rates] at y u i j
  have ny : 0 ≤ w.y := by
    by_contra! h
    nlinarith only [y,h,mul_neg_of_neg_of_pos h pv]
  have nu : 0 ≤ w.u := by
    by_contra! h
    nlinarith only [u,h,mul_neg_of_neg_of_pos h pv]
  have h := one_div_le_one_div_of_le pv hv
  norm_num at h hv
  rw [show 671 / 5 / (1844 / 5 * v) = 671 / 1844 * v⁻¹ by field_simp] at j
  linarith only [i,j,h,ny,nu,mul_le_mul_of_nonneg_left hv ny,mul_le_mul_of_nonneg_left hv nu]

theorem unbounded (M : ℝ) :
    ∃ v : ℝ, ∃ pv : 0 < v, v ≤ 0.05 ∧ M < rates v v 5 ∧
      Robust.good (rates v v,1,3.21+v,500) ∧
      ∀ w, ¬ (Vertex (prices v v pv) 1 w 0 0 ∧ Vertex (prices v v pv) 1 w 500 0) := by
  let v := 0.05/(|M|+1)
  have pv : 0 < v := by unfold v; positivity
  have hv : v ≤ 0.05 := div_le_self (by norm_num) (by linarith [abs_nonneg M])
  refine ⟨v,pv,hv,?_,(fast_global pv (hv.trans (by norm_num))).2.2.2,excluded pv hv⟩
  norm_num [rates,v]
  field_simp
  linarith [le_abs_self M,abs_nonneg M]

end Fast
#print axioms Fast.unbounded
end
end GlobalEnvZ.Crossing.Net
