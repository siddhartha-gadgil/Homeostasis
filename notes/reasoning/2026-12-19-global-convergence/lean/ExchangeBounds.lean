import ExchangePeak
namespace GlobalEnvZ.Exchange
open Width Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

variable {u : V} {a b : ℝ}
theorem Bound.y (h : Bound k m t) : 0 < cost k t :=
  add_pos_of_pos_of_nonneg (lt_max_of_lt_left (div_pos (h.pos 10) h.gap)) (le_max_right _ _)

theorem Peak.two (h : Peak k m t x p u a b) (e : u 1 = 1) : a < k 4*g t := by
  have f := h.bd.pos 4
  rcases (h.hi 5).eq_or_lt with d|d
  · exact (h.regular 5 (by norm_num) (by norm_num) (by norm_num) d).trans_lt (mul_pos f h.bd.gap)
  rw [h.upper 1 e]
  simp [rate,e]
  apply mul_lt_mul_of_pos_left _ f
  linarith only [d,mul_le_mul_of_nonneg_left (show u 0-u 6 ≤ 1 by
    linarith only [h.hi 0,h.lo 6]) h.bd.gap.le]

theorem Peak.eight (h : Peak k m t x p u a b) (e : u 0 = 1) : a < m := by
  have hk := h.bd.pos
  rcases (h.hi 3).eq_or_lt with d|d
  · exact (h.regular 3 (by norm_num) (by norm_num) (by norm_num) d).trans_lt
      ((hk 3).trans_le h.bd.off)
  have n := mul_neg_of_pos_of_neg (add_pos (hk 1) (hk 2)) (sub_neg.mpr d)
  have m0 := mul_le_mul_of_nonneg_right h.bd.off (h.lo 6)
  have m1 := mul_le_mul_of_nonneg_right h.bd.mix (sub_nonneg.mpr (h.hi 6))
  have q := h.upper 0 e
  simp [rate,e] at q
  unfold g at q m1
  linarith only [q,n,m0,m1,mul_le_mul_of_nonneg_left (h.hi 4) (hk 0).le,
    mul_le_mul_of_nonneg_left (h.hi 1) (hk 3).le,mul_nonneg (hk 3).le (h.lo 5)]

theorem Peak.nine (h : Peak k m t x p u a b) (e : u 6 = 1) : a < cost k t := by
  have hk := h.bd.pos
  rcases (h.hi 4).eq_or_lt with d|d
  · exact (h.regular 4 (by norm_num) (by norm_num) (by norm_num) d).trans_lt h.bd.y
  have n := mul_lt_mul_of_pos_left d (hk 0)
  have q := h.upper 6 e
  simp [rate,e] at q
  have i := segmentMax (residual k t+t*(k 0-k 3)) (1-u 0)
    (sub_nonneg.mpr (h.hi 0)) (sub_le_self _ (h.lo 0))
  have j := mul_le_mul_of_nonneg_right (le_max_left (k 10/g t) (t*k 3/g t))
    (sub_nonneg.mpr (h.hi 5))
  have l := mul_le_mul_of_nonneg_right (le_max_right (k 10/g t) (t*k 3/g t)) (h.lo 5)
  have z := mul_le_mul_of_nonneg_left (h.hi 3) h.bd.res
  have y := mul_le_mul_of_nonneg_left (h.hi 4) (div_pos (hk 10) h.bd.gap).le
  have w := mul_nonneg (div_nonneg (mul_nonneg h.bd.nn (hk 3).le) h.bd.gap.le) (h.lo 1)
  have c := div_mul_cancel₀ (t*k 3) h.bd.gap.ne'
  have r : g t = 1-t := rfl
  have r0 := congrArg (fun q => k 0*q) r
  unfold cost
  linarith only [n,q,i,j,l,z,y,w,c,congrArg (fun q => q*u 0) c,r0]

theorem Peak.lt (h : Peak k m t x p u a b) : a < m := by
  obtain ⟨i,hi⟩ := h.top
  by_cases x : i = 0
  · subst i; exact h.eight hi
  by_cases y : i = 1
  · subst i; linarith only [h.two hi,h.bd.two]
  by_cases z : i = 6
  · subst i; linarith only [h.nine hi,h.bd.nine]
  exact (h.regular i x y z hi).trans_lt ((h.bd.pos 3).trans_le h.bd.off)

theorem Peak.pos (h : Peak k m t x p u a b) : 0 < a := by
  linarith only [h.flip.lt,h.diff]

theorem Peak.cases (h : Peak k m t x p u a b) : u 0 = 1 ∨ u 1 = 1 ∨ u 6 = 1 := by
  obtain ⟨i,hi⟩ := h.top
  by_cases x : i = 0
  · subst i; exact .inl hi
  by_cases y : i = 1
  · subst i; exact .inr (.inl hi)
  by_cases z : i = 6
  · subst i; exact .inr (.inr hi)
  exact (h.pos.not_ge (h.regular i x y z hi)).elim

theorem Peak.two_eight (h : Peak k m t x p u a b) (y : u 1 = 1) (z : u 0 = 0) : False := by
  apply h.pos.not_ge
  rw [h.upper 1 y]
  simp [rate,y,z]
  apply mul_nonpos_of_nonneg_of_nonpos (h.bd.pos 4).le
  linarith only [h.hi 5,mul_nonneg h.bd.gap.le (h.lo 6)]

theorem Peak.free (h : Peak k m t x p u a b) : 0 < u 4 := by
  rcases (h.lo 4).eq_or_lt with d|d
  · exact absurd (h.flip.regular 4 (by norm_num) (by norm_num) (by norm_num)
      (by simp [← d])) h.flip.pos.not_ge
  exact d

theorem Peak.two_nine (h : Peak k m t x p u a b) (y : u 1 = 1) (z : u 6 = 0) : False := by
  have q := h.upper 1 y
  have r := h.lower 6 z
  simp [rate,y,z] at q r
  have v := segmentMax (k 4*g t+residual k t+t*(k 0-k 3)) (u 0) (h.lo 0) (h.hi 0)
  have l := mul_le_mul_of_nonneg_right (le_max_left (k 10/g t) (t*k 3/g t-k 4)) (h.lo 5)
  have j := mul_le_mul_of_nonneg_right (le_max_right (k 10/g t) (t*k 3/g t-k 4))
    (sub_nonneg.mpr (h.hi 5))
  have n := mul_pos (h.bd.pos 0) h.free
  have w := mul_nonneg (div_pos (h.bd.pos 10) h.bd.gap).le (h.lo 4)
  have c := div_mul_cancel₀ (t*k 3) h.bd.gap.ne'
  have m0 := h.bd.joint
  unfold pair at m0
  linarith only [q,r,v,l,j,n,w,congrArg (fun q => q*u 0) c,
    mul_nonneg h.bd.res (h.lo 3),h.diff,m0]

theorem Peak.eight_nine (h : Peak k m t x p u a b) (y : u 0 = 1) (z : u 6 = 0) : False := by
  have f := h.bd.pos
  have d := h.bd.gap
  have eq : a-b = (k 2*(u 3-1)-k 3*(u 5-u 1+g t)-k 10*(u 4-u 5))/g t := by
    rw [h.upper 0 y,h.lower 6 z]
    simp [rate,y,z,residual]
    field_simp
    unfold g
    ring
  let M := max (k 10/g t) (t*k 3/g t)
  have i : k 10 ≤ M*g t := (div_le_iff₀ d).mp (le_max_left _ _)
  have j : t*k 3 ≤ M*g t := (div_le_iff₀ d).mp (le_max_right _ _)
  have l : a-b < M := by
    rw [eq,div_lt_iff₀ d]
    have w := mul_le_mul_of_nonneg_right i (h.lo 5)
    have v := mul_le_mul_of_nonneg_right j (sub_nonneg.mpr (h.hi 5))
    have e : k 3*g t = k 3-t*k 3 := by unfold g; ring
    linarith only [w,v,e,mul_pos (f 10) h.free,
      mul_le_mul_of_nonneg_left (h.hi 3) (f 2).le,
      mul_le_mul_of_nonneg_left (h.hi 1) (f 3).le,
      mul_nonneg (mul_nonneg (f 3).le d.le) (h.lo 5),congrArg (fun q => q*u 5) e]
  have mc : M ≤ cost k t := le_add_of_nonneg_right (le_max_right _ _)
  linarith only [l,mc,h.diff,h.bd.nine]

theorem Peak.impossible (h : Peak k m t x p u a b) : False := by
  rcases h.cases with i|i|i <;> rcases h.flip.cases with j|j|j
  · linarith
  · exact h.flip.two_eight j (by simp [i])
  · exact h.eight_nine i (by linarith)
  · exact h.two_eight i (by linarith)
  · linarith
  · exact two_nine h i (by linarith)
  · exact h.flip.eight_nine j (by simp [i])
  · exact two_nine h.flip j (by simp [i])
  · linarith

end
end GlobalEnvZ.Exchange
