import OutputRange

namespace GlobalEnvZ.Output
open Nine LeanTheory.CRN.Design Regulator
noncomputable section
variable {k : Nine.Rates} {m E R u v l j : ℝ} {x y : Species}

theorem Realizes.budget (h : Realizes k m E R u l x) (hp : ∀ i, 0 < k i) (hm : 0 < m) :
    E = x 5+x 3+timeCost k m*((k 7+m)*x 5+m*x 3)+k 0*x 7/(k 0+m) := by
  have ht : ∀ i, 0 < tune k l i := by
    intro i
    fin_cases i <;> first | exact h.1 | exact hp 0 | exact hp 1 | exact hp 2 | exact hp 3 | exact hp 4 | exact hp 5 | exact hp 6 | exact hp 7 | exact hp 9 | exact hp 10
  rw [← h.balances.1.phosphate]
  exact sensor_balance (k := tune k l) ht hm h.2.1 h.2.2.1

private theorem compare_c (h : Realizes k m E R u l x) (g : Realizes k m E R v j y)
    (hp : ∀ i, 0 < k i) (hm : 0 < m) (hc : x 5 < y 5) (hr : y 4 ≤ x 4) :
    y 7 < x 7 := by
  have hx := h.2.1.1
  have hy := g.2.1.1
  have hb := hp 5
  have hj := hp 7
  have hi := hp 6
  have ha := hp 0
  have ht := time_pos hp hm
  have h3 : x 3 < y 3 := by
    by_contra! hn
    have e := mul_le_mul (mul_le_mul_of_nonneg_left hn hb.le) hr (hy 4).le
      (mul_pos hb (hx 3)).le
    rw [g.balances.1.transfer,h.balances.1.transfer] at e
    exact (mul_lt_mul_of_pos_left hc (by positivity : 0 < k 6+k 7+m)).not_ge e
  by_contra! hn
  have e := add_lt_add_of_lt_of_le
    (add_lt_add (add_lt_add hc h3) (mul_lt_mul_of_pos_left
      (add_lt_add (mul_lt_mul_of_pos_left hc (add_pos hj hm))
        (mul_lt_mul_of_pos_left h3 hm)) ht))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn ha.le) (add_pos ha hm).le)
  rw [← h.budget hp hm,← g.budget hp hm] at e
  exact lt_irrefl _ e

theorem Realizes.pools (h : Realizes k m E R u l x) (g : Realizes k m E R v j y)
    (hp : ∀ i, 0 < k i) (hm : 0 < m) (huv : u < v) :
    y 7 < x 7 ∧ y 4 < x 4 ∧ x 6 < y 6 := by
  have a := h.balances.1
  have b := g.balances.1
  have d := mul_lt_mul_of_pos_left huv hm
  have hh : y 7 < x 7 := by
    by_contra! hn
    have hc : x 5 < y 5 := by
      apply lt_of_mul_lt_mul_left _ (hp 7).le
      linarith only [a.bound,b.bound,d,mul_le_mul_of_nonneg_left hn (hp 10).le]
    exact (compare_c h g hp hm hc (by linarith only [a.free,b.free,hc,huv])).not_ge hn
  refine ⟨hh,?_,by linarith only [hh,huv,a.output,b.output]⟩
  by_contra! hn
  exact hh.not_ge (compare_c g h hp hm (by linarith only [a.free,b.free,hn,huv]) hn).le


theorem Realizes.antitone (h : Realizes k m E R u l x) (g : Realizes k m E R v j y)
    (hp : ∀ i, 0 < k i) (hm : 0 < m) (huv : u < v) : j < l := by
  obtain ⟨hh,hr,hy⟩ := h.pools g hp hm huv
  obtain ⟨a,ea⟩ := h.balances
  obtain ⟨b,eb⟩ := g.balances
  have px := h.2.1.1
  have py := g.2.1.1
  have pu : 0 < u := by rw [← h.2.2.2]; exact add_pos (px 6) (px 7)
  have c : x 5*y 7 < y 5*x 7 := by
    apply lt_of_mul_lt_mul_left _ (hp 7).le
    linarith only [congrArg (fun w => w*y 7) a.bound,congrArg (fun w => w*x 7) b.bound,
      mul_lt_mul_of_pos_left (mul_lt_mul huv hh.le (py 7) (pu.trans huv).le) hm]
  have p : x 3*y 7 < y 3*x 7 := by
    apply lt_of_mul_lt_mul_right _ (py 4).le
    apply lt_of_mul_lt_mul_left _ (hp 5).le
    linarith only [congrArg (fun w => w*y 7) a.transfer,congrArg (fun w => w*x 7) b.transfer,
      mul_lt_mul_of_pos_left c (add_pos (add_pos (hp 6) (hp 7)) hm),
      mul_lt_mul_of_pos_left hr (mul_pos (mul_pos (hp 5) (px 3)) (py 7))]
  have t : x 2*y 7 < y 2*x 7 := by
    apply lt_of_mul_lt_mul_left _ (hp 4).le
    linarith only [congrArg (fun w => w*y 7) a.phosphate,congrArg (fun w => w*x 7) b.phosphate,
      mul_lt_mul_of_pos_left c (add_pos (hp 7) hm),mul_lt_mul_of_pos_left p hm]
  have z : x 1*y 7 < y 1*x 7 := by
    apply lt_of_mul_lt_mul_left _ (hp 2).le
    linarith only [congrArg (fun w => w*y 7) a.nucleotide,congrArg (fun w => w*x 7) b.nucleotide,
      mul_lt_mul_of_pos_left t (add_pos (add_pos (hp 3) (hp 4)) hm)]
  have d : x 0*y 7 < y 0*x 7 := by
    apply lt_of_mul_lt_mul_left _ (add_pos (hp 0) hm).le
    linarith only [congrArg (fun w => w*y 7) a.adp,congrArg (fun w => w*x 7) b.adp,
      mul_lt_mul_of_pos_left z (hp 1)]
  by_contra! hn
  have e := mul_lt_mul_of_pos_left (mul_lt_mul d hy.le (px 6) (mul_pos (py 0) (px 7)).le) h.1
  linarith only [e,congrArg (fun w => w*y 7) ea,congrArg (fun w => w*x 7) eb,
    mul_le_mul_of_nonneg_right hn (mul_pos (mul_pos (py 0) (py 6)) (px 7)).le]

#print axioms Realizes.antitone
end
end GlobalEnvZ.Output
