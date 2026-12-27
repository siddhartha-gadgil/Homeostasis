import ChemicalGlobal

namespace GlobalEnvZ.Chemical
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
noncomputable section

variable {k : Nine.Rates} {x : Species} {m E R : ℝ}

def residence (k : Nine.Rates) (m : ℝ) :=
  1/k 4 + (1+k 1/k 0)*(k 3+k 4+m)/(k 2*k 4)

def required (k : Nine.Rates) := max (V k-k 6) 0/k 5

def sufficient (k : Nine.Rates) (m R : ℝ) :=
  R + (1+residence k m*(k 5*R+m))*required k

def closedBound (k : Nine.Rates) (R : ℝ) :=
  (1+k 7*residence k 0+k 7/k 10)*(R-Growth.Y k)+required k

theorem residence_pos (hp : ∀ i, 0 < k i) (hm : 0 ≤ m) : 0 < residence k m := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  unfold residence
  positivity

theorem nucleotide (hp : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) :
    x 0+x 1+x 2 ≤ residence k m*(k 4*x 2) := by
  have e0 := hx.2 0
  have e2 := hx.2 2
  have e7 := hx.2 7
  norm_num [envz_field] at e0 e2 e7
  have h0 := hp 0
  have h2 := hp 2
  have h4 := hp 4
  have a : x 0 ≤ k 1/k 0*x 1 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]
    linarith only [e0,e7,mul_nonneg hm (hx.1 0).le,mul_nonneg hm (hx.1 7).le]
  have z : (k 3+k 4+m)*x 2 = k 2*x 1 := by linarith only [e2]
  have eq : residence k m*(k 4*x 2) = x 2+(1+k 1/k 0)*x 1 := by
    unfold residence
    rw [add_mul,show (1:ℝ)/k 4*(k 4*x 2) = x 2 by field_simp]
    congr 1
    field_simp
    linarith only [congrArg (fun t => (k 0+k 1)*t) z]
  linarith only [a,eq]

theorem via_totals (hp : ∀ i, 0 < k i) (hm : 0 ≤ m) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (h : sufficient k m R ≤ E) : V k ≤ k 6+k 5*x 3 := by
  have e3 := hx.2 3
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  norm_num [envz_field,envzCons] at e3 t0 t1
  have hb := hp 5
  have hT := residence_pos hp hm
  have r : x 4 ≤ R := by linarith only [t1,hx.1 5,hx.1 6,hx.1 7]
  have f : k 4*x 2 ≤ (k 5*R+m)*x 3 := by
    linarith only [e3,mul_pos (hp 6) (hx.1 5),
      mul_le_mul_of_nonneg_left r (mul_pos hb (hx.1 3)).le]
  unfold sufficient at h
  have b : required k ≤ x 3 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+residence k m*(k 5*R+m) by positivity)
    linarith only [h,t0,t1,hx.1 4,hx.1 6,nucleotide hp hm hx,
      mul_le_mul_of_nonneg_left f hT.le]
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans ((div_le_iff₀' hb).mp b))

theorem via_closed (hp : ∀ i, 0 < k i)
    (hx : Growth.PositiveSteady k 0 E R x) (tx : envzCons x = ![E,R])
    (h : closedBound k R ≤ E) : V k ≤ k 6+k 5*x 3 := by
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  norm_num [envzCons] at t0 t1
  obtain ⟨hy,_,_,hf,ho,_⟩ := closed_balances k E R x hp hx
  change x 6 = Growth.Y k at hy
  have hc : x 5 ≤ R-Growth.Y k := by linarith only [hy,t1,hx.1 4,hx.1 7]
  have hb := hp 5
  have hj := hp 7
  have hO := hp 10
  have hT := residence_pos hp (le_refl (0:ℝ))
  have eq : k 7/k 10*x 5 = x 7 := by
    rw [div_mul_eq_mul_div,div_eq_iff hO.ne']
    linarith only [ho]
  have ht := nucleotide hp le_rfl hx
  rw [← hf] at ht
  unfold closedBound at h
  have b : required k ≤ x 3 := by
    linarith only [h,t0,eq,ht,mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 1+k 7*residence k 0+k 7/k 10 by positivity)]
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans ((div_le_iff₀' hb).mp b))

theorem totals (h : Order k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R)
    (bound : sufficient k m R ≤ E ∨ (m = 0 ∧ closedBound k R ≤ E)) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Stable k m E R x := by
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with hm|hm
    · subst m
      let q := h.config (v := max (V k-k 6) 0) (le_max_right _ _)
        (by linarith [le_max_left (V k-k 6) 0])
      exact closed_exists q.witness he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists h.pos hm he hr
      exact ⟨x,hx,Critical.equilibrium_totals hm x hx.2⟩
  refine ⟨x,hx,tx,rate_order h hm he hr hx tx ?_⟩
  rcases bound with b|⟨rfl,b⟩
  · exact via_totals h.pos hm hr hx tx b
  · exact via_closed h.pos hx tx b

#print axioms via_totals
#print axioms via_closed
#print axioms totals
end
end GlobalEnvZ.Chemical
