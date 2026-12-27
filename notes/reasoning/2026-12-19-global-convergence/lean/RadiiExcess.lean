import RadiiSupply
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

variable {f : ℝ}

theorem abundance_frame (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hf : (delivery k m) ≤ f*m) (le : f ≤ M) (fast : M ≤ k 10/m)
    (margin : 2*(k 0*(k 0+k 1)+k 1*(M*m)) ≤ m^2) :
    Shift k m M (k 10/m) ((f-M)/(1+f)) M (k 10/k 0) := by
  have a := hk 0
  have b := hk 1
  have o := hk 10
  have pf : 0 < f := pos_of_mul_pos_left ((delivery_pos hk hm).trans_le hf) hm.le
  have pm := pf.trans_le le
  let d := (f-M)/(1+f)
  have e : d*(1+f) = f-M := div_mul_cancel₀ _ (by positivity)
  have u : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (by positivity)
  refine ⟨⟨hk,hm,pm,?_,le_rfl,u.trans zero_le_one,?_,?_,?_,div_pos o hm,by linarith⟩,
    div_mul_cancel₀ _ a.ne',?_,?_⟩
  · change 0 < M+d
    linarith only [mul_nonpos_of_nonpos_of_nonneg u pf.le,e,pf]
  · change (delivery k m)*(1-d) ≤ m*(M+d)
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ 1-d by linarith),
      congrArg (fun z => z*m) e]
  · rw [sub_self,mul_zero]; positivity
  · exact Or.inl (show m*(k 10/m) = k 10 by field_simp).ge
  · apply div_lt_div_of_pos_left o a
    by_contra! hi
    linarith only [margin,mul_pos b (mul_pos pm hm),mul_pos a b,pow_le_pow_left₀ hm.le hi 2,sq_pos_of_pos hm]
  field_simp
  linarith only [margin]

theorem excess (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hf : (delivery k m) ≤ f*m) (le : f ≤ M)
    (margin : 2*(k 0*(k 0+k 1)+k 1*(M*m)) ≤ m^2)
    (fallback : 2*(k 0*(f-1)+k 1*f) ≤ m)
    (supply : f*E*(k 10/m-M) ≤ (M-f)*(R-f*E)) :
    Robust.good (k,m,E,R) := by
  have j := hk 7
  have o := hk 10
  have pf := delivery_pos hk hm
  have p : firstRate k m ≤ max (f*m) (k 10) := by
    unfold firstRate serial
    apply max_le
    · apply le_trans _ (le_max_left _ _)
      apply le_trans _ hf
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (delivery k m),mul_pos pf hm]
    apply le_trans _ (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_pos j hm,mul_pos o hm]
  rcases le_total M (k 10/m) with fast|slow
  · have a := abundance_frame hk hm hf le fast margin
    obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
    apply Robust.good_of_isolated (show Robust.valid (k,m,E,R) from ⟨hk,hm,he,hr⟩)
    intro S h x hx y hy
    have core := Area.of_core h ⟨x,hx⟩
    have eq := a.singleton core hp (automatic hk hm _) (fun _ hz => reserve hk hm hf le supply fast hp core hz)
    exact (eq x hx).trans (eq y hy).symm
  rcases le_total (firstRate k m) (k 10+m) with h|h
  · have u := p.trans (max_le (mul_le_mul_of_nonneg_right le hm.le) ((div_le_iff₀ hm).mp slow))
    apply cancellation hk hm h _ he hr
    linarith only [margin,mul_le_mul_of_nonneg_left u (hk 1).le]
  have g : firstRate k m ≤ f*m := by
    rcases le_max_iff.mp p with v|v
    · exact v
    linarith
  apply all_totals hk hm _ he hr
  rw [show secondRate k m = firstRate k m-m from max_eq_right (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right fallback hm.le,
    mul_le_mul_of_nonneg_left g (hk 0).le,mul_le_mul_of_nonneg_left g (hk 1).le]

theorem effective_excess (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (f : (delivery k m) ≤ 9/5*m) (o : k 10 ≤ 10*m) : Robust.good (k,m,E,R) := by
  apply excess (M := 20/9) hk hm he (lt_of_lt_of_le (by positivity) ab) f (by norm_num)
  · have l := mul_le_mul a (add_le_add a b) (add_pos (hk 0) (hk 1)).le (by positivity)
    linarith only [l,mul_le_mul_of_nonneg_right b hm.le,sq_pos_of_pos hm]
  · linarith only [a,b,hm]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mpr o) he.le,ab,he]

#print axioms abundance_frame
#print axioms excess
#print axioms effective_excess

theorem thirty_five (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (f : min (k 2) (k 4) ≤ 9/5*m) (o : k 10 ≤ 10*m) : Robust.good (k,m,E,R) :=
  effective_excess hk hm he ab a b ((delivery_le hk hm).trans f) o

#print axioms thirty_five
end
end GlobalEnvZ.Width.Radii
