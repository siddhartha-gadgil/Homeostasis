import AreaChain
namespace GlobalEnvZ.Area
noncomputable section

variable {ι : Type} {Y m : ℝ}

namespace Chain
variable (c : Chain ι Y)

theorem stock {H : ℝ} (hh : ∀ j, c.h j ≤ H) :
    ∀ j, c.a j+c.h j ≤ 2.25+1.08*H := by
  obtain ⟨i,mi,di⟩ := c.maximum 1 0 0 1 0
  obtain ⟨j,mj,dj⟩ := c.maximum 1 1 0 1 0
  obtain ⟨k,mk,dk⟩ := c.maximum 1 1 1 1 0
  simp only [zero_mul,one_mul,add_zero] at *
  have l (x) := c.lower x
  obtain ⟨a,_,_,h⟩ := c.nn i
  obtain ⟨e,z,_,g⟩ := c.nn j
  obtain ⟨f,u,t,w⟩ := c.nn k
  have d := mul_le_mul_of_nonneg_right (l i) (add_nonneg a h)
  have p := mul_le_mul_of_nonneg_right (l j) (add_nonneg (add_nonneg e z) g)
  have q := mul_le_mul_of_nonneg_right (l k) (add_nonneg (add_nonneg (add_nonneg f u) t) w)
  intro x
  linarith only [di,dj,dk,d,p,q,mi x,mj i,mi j,mk j,mj k,hh i,h]

theorem envelope (sign : ∀ i, 1 ≤ c.L i → 0 ≤ c.y i) (hy : 2 ≤ Y) : ∃ H : ℝ, 2.4 ≤ H ∧ H ≤ 14.2 ∧ H ≤ 2*Y-1.25 ∧
    ∀ i, c.h i ≤ H ∧ c.t i ≤ H ∧ c.y i+0.625*c.h i ≤ 8.85 := by
  obtain ⟨r,mr,dr⟩ := c.maximum 0 0 0 1 0
  obtain ⟨u,mu,du⟩ := c.maximum 0 1 0 0 0
  obtain ⟨v,mv,dv⟩ := c.maximum 0 0 1 0 0
  obtain ⟨p,mp,dp⟩ := c.maximum 0 0.15 0.125 0.625 1
  simp only [zero_mul,one_mul,zero_add,add_zero] at *
  have b := c.stock mr
  let M := 0.15*c.z p + 0.125*c.t p + 0.625*c.h p + c.y p
  have alt : M ≤ 8.85 ∨ M ≤ 1.62*(1.4875+0.162*c.h r) := by
    by_cases h : M ≤ 8.85
    · exact .inl h
    have lo := mul_le_mul_of_nonneg_right (c.lower p) (show 0 ≤ M by linarith)
    unfold M at *
    obtain ⟨a,z,t,g⟩ := c.nn p
    rcases le_or_gt 1 (c.L p) with e|e
    · left
      linarith only [lo,dp,mul_le_mul_of_nonneg_right e a,c.shifted p,c.source p,z,t,g]
    right
    linarith only [lo,dp,c.source p,c.sign p e,mul_nonneg (c.output p).1 a,b p,z,t,g]
  have qa : 1.98*c.h r ≤ c.L r*c.a r := by
    linarith only [dr,mul_le_mul_of_nonneg_right (c.lower r) (c.nn r).2.2.2]
  have high : c.h r ≤ 14.2 := by
    by_cases e : c.L r < 1
    · linarith only [qa,mul_le_mul_of_nonneg_right e.le (c.nn r).1,b r]
    have pos : 0 ≤ c.y r := sign r (le_of_not_gt e)
    unfold M at alt
    rcases alt with h|h <;> linarith only [h,pos,mp r,(c.nn r).2.1,(c.nn r).2.2.1]
  have bm : M ≤ 8.85 := by rcases alt with h|h <;> linarith
  have sharp : c.h r ≤ 2*Y-1.25 := by
    by_cases e : 7.725 ≤ Y
    · linarith
    have a := mul_le_mul_of_nonneg_left (b r) (by linarith : 0 ≤ Y)
    have k := mul_le_mul_of_nonneg_right (c.output r).2 (c.nn r).1
    by_contra! bad
    linarith only [qa,k,a,mul_nonneg (by linarith : 0 ≤ 1.98-0.08*Y)
      (sub_nonneg.mpr bad.le),mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ 7.725-Y),hy]
  let H := max 2.4 (c.h r)
  have hh : c.h r ≤ H := le_max_right _ _
  have hn : 2.4 ≤ H := le_max_left _ _
  refine ⟨H,hn,max_le (by norm_num) high,max_le (by linarith) sharp,?_⟩
  intro i
  refine ⟨(mr i).trans hh,?_,?_⟩
  · linarith only [mu v,mv u,mv i,du,dv,b u,hn,hh,(c.nn u).2.2.2,
      mul_le_mul_of_nonneg_right (c.lower v) (c.nn v).2.2.1,
      mul_le_mul_of_nonneg_right (c.lower u) (c.nn u).2.1]
  · unfold M at bm
    linarith only [mp i,bm,(c.nn i).2.1,(c.nn i).2.2.1]

#print axioms envelope
end Chain
end
end GlobalEnvZ.Area
