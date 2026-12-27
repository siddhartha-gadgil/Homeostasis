import OutputBalance
namespace GlobalEnvZ.Output
open Nine LeanTheory.CRN.Design
noncomputable section
variable {k : Nine.Rates} {m E R u c l : ℝ} {x : Species}

theorem construct (hp : ∀ i, 0 < k i) (hm : 0 < m)
    (hflux : k 2*k 4 ≤ k 1*k 10) (hu : 0 < u) (heu : E < u)
    (hd : floorC k m u < c) (hc : c < R-u) (he : cost k m R u c = E) :
    ∃ x : Species, (∀ i, 0 < x i) ∧ Balances k m E R u c x := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have h10 := hp 10
  have cp := (show 0 < floorC k m u by unfold floorC; positivity).trans hd
  have pr := sub_pos.mpr hc
  have hpos := sub_pos.mpr ((div_lt_iff₀' h7).mp hd)
  let h := (k 7*c-m*u)/k 10
  let p := (k 6+k 7+m)*c/(k 5*(R-u-c))
  let t := ((k 7+m)*c+m*p)/k 4
  let z := (k 3+k 4+m)*t/k 2
  let a := (k 1*z-m*h)/(k 0+m)
  have ph : 0 < h := div_pos hpos h10
  have pp : 0 < p := by unfold p; positivity
  have pt : 0 < t := by unfold t; positivity
  have pz : 0 < z := by unfold z; positivity
  have eh : k 10*h = k 7*c-m*u := mul_div_cancel₀ _ h10.ne'
  have ep : k 5*p*(R-u-c) = (k 6+k 7+m)*c := by unfold p; field_simp
  have et : k 4*t = (k 7+m)*c+m*p := mul_div_cancel₀ _ h4.ne'
  have ez : k 2*z = (k 3+k 4+m)*t := mul_div_cancel₀ _ h2.ne'
  have ea : (k 0+m)*a = k 1*z-m*h := mul_div_cancel₀ _ (add_pos h0 hm).ne'
  have enough : k 10*h < k 4*t := by
    linarith only [eh,et,mul_pos hm hu,mul_pos hm cp,mul_pos hm pp]
  have pa : 0 < a := by
    apply div_pos _ (by positivity)
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_left _ (mul_pos h2 h4).le
    linarith only [mul_le_mul_of_nonneg_right hflux (mul_pos hm ph).le,
      mul_lt_mul_of_pos_left enough (mul_pos h1 hm),
      congrArg (fun w => k 1*k 4*w) ez,
      show 0 < k 1*k 4*k 3*t by positivity,show 0 < k 1*k 4*k 4*t by positivity]
  have total := (accounting hp hm hc eh ep et ez ea).symm.trans he
  have py : h < u := by linarith only [total,heu,pa,pz,pt,pp,cp]
  refine ⟨![a,z,t,p,R-u-c,c,u-h,h],?_,⟨rfl,eh,rfl,rfl,ep,et,ez,ea,total⟩⟩
  intro i
  fin_cases i <;> simp <;> assumption

theorem realize (hp : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : ∀ i, 0 < x i) (h : Balances k m E R u c x) :
    ∃ l, Realizes k m E R u l x := by
  let l := (k 9+k 10+m)*x 7/(x 0*x 6)
  have hl : 0 < l := div_pos (mul_pos (add_pos (add_pos (hp 9) (hp 10)) hm) (hx 7))
    (mul_pos (hx 0) (hx 6))
  have eq : l*x 0*x 6 = (k 9+k 10+m)*x 7 := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos (hx 0) (hx 6)).ne'
  obtain ⟨rfl,e1,e2,e3,e4,e5,e6,e7,e8⟩ := h
  have mu := congrArg (fun w => m*w) e2
  have mr := congrArg (fun w => m*w) e3
  have me := congrArg (fun w => m*w) e8
  refine ⟨l,hl,⟨hx,?_⟩,?_,by linarith⟩
  · intro i
    fin_cases i <;> norm_num [tune,envz_field] <;>
      linarith only [eq,e1,e4,e5,e6,e7,mu,mr,me]
  · ext i
    fin_cases i <;> simp [envzCons] <;> linarith

#print axioms construct
#print axioms realize
end
end GlobalEnvZ.Output
