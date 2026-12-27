import RadiiBlendBounds
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

variable {b : ℝ}

theorem productive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (rel : k 0 ≤ k 3+k 4) (pb : 0 < b) (ub : b ≤ 1)
    (kin : k 4 ≤ b*(k 3+k 4+k 2*(1-b)))
    (hp : Growth.PositiveSteady k m E R p)
    (cost : (b*k 2+turnoverRate k p)*(k 0+k 1) ≤ m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨a,c,e⟩ := fraction_spec hk hp
  apply mixed_global hk hm he hr hp a c e pb ub (.inr rel) kin
  rw [← mul_div_assoc,div_le_iff₀ (add_pos (add_pos hm (hk 0)) (hk 1))]
  exact cost

theorem productive_input (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (rel : k 0 ≤ k 3+k 4) (pb : 0 < b) (ub : b ≤ 1)
    (kin : k 4 ≤ b*(k 3+k 4+k 2*(1-b)))
    (cost : (k 1*b*k 2+(k 0+m)*inputRate k m)*(k 0+k 1) ≤ k 1*m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  apply productive hk hm he hr rel pb ub kin hp
  apply le_of_mul_le_mul_left _ (hk 1)
  linarith only [cost,mul_lt_mul_of_pos_right (turnover_input hk hm hp) (add_pos (hk 0) (hk 1))]

theorem productive_ratio (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (rel : k 0 ≤ k 3+k 4)
    (cost : k 2*k 4*(k 0+k 1) ≤ k 1*m*(k 3+k 4)) : Robust.good (k,m,E,R) := by
  have d := add_pos (hk 3) (hk 4)
  let l := k 4/(k 3+k 4)
  have pl := div_pos (hk 4) d
  have ul : l ≤ 1 := (div_le_one d).mpr (by linarith only [hk 3])
  have pr : l*(k 3+k 4) = k 4 := div_mul_cancel₀ _ d.ne'
  have le : inputRate k m ≤ l*k 2 := by
    rw [inputRate,div_le_iff₀ (add_pos d hm)]
    linarith only [congrArg (fun z => z*k 2) pr,mul_pos (mul_pos pl (hk 2)) hm]
  have h : l*k 2*(k 0+k 1) ≤ k 1*m := by
    apply le_of_mul_le_mul_right _ d
    linarith only [cost,congrArg (fun z => z*k 2*(k 0+k 1)) pr]
  apply productive_input hk hm he hr rel pl ul
  · linarith only [pr,mul_nonneg (mul_pos pl (hk 2)).le (sub_nonneg.mpr ul)]
  linarith only [mul_le_mul_of_nonneg_right h (add_pos (add_pos hm (hk 0)) (hk 1)).le,
    mul_le_mul_of_nonneg_left le (mul_pos (add_pos (hk 0) hm) (add_pos (hk 0) (hk 1))).le]

theorem catalytic_sum (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (rel : k 0 ≤ k 3+k 4) (cost : (k 4+k 10)*(k 0+k 1) ≤ m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  rcases le_total (k 2) (k 4) with lo|hi
  · exact exchange_sum hk hm he hr ((mul_le_mul_of_nonneg_right (add_le_add_left lo _)
      (add_pos (hk 0) (hk 1)).le).trans cost)
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  have pl := div_pos (hk 4) (hk 2)
  have e := div_mul_cancel₀ (k 4) (hk 2).ne'
  apply productive hk hm he hr rel pl ((div_le_one (hk 2)).mpr hi) _ hp
  · rw [e]
    have v := (turnover_bounds hk hm hp).trans_le (min_le_left _ _)
    linarith only [cost,mul_lt_mul_of_pos_right v (add_pos (hk 0) (hk 1))]
  linarith only [e,congrArg (fun z => k 4/k 2*z) e,mul_pos pl (hk 3)]

#print axioms productive
#print axioms productive_input
#print axioms productive_ratio
#print axioms catalytic_sum
end
end GlobalEnvZ.Width.Radii
