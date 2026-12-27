import RadiiBlendGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

def fraction (k : Nine.Rates) (p : Species) := k 10/(k 9+k 10+k 8*p 6)

def turnoverRate (k : Nine.Rates) (p : Species) := fraction k p*(k 8*p 6)

theorem fraction_spec (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R p) :
    0 < fraction k p ∧ fraction k p ≤ 1 ∧
    fraction k p*(k 9+k 10+k 8*p 6) = k 10 := by
  have b := mul_pos (hk 8) (hp.1 6)
  have o := hk 10
  have n := hk 9
  unfold fraction
  exact ⟨div_pos o (by positivity),(div_le_one (by positivity)).mpr (by linarith),
    div_mul_cancel₀ _ (by positivity)⟩

theorem turnover_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p)
    (cost : (k 2+turnoverRate k p)*(k 0+k 1) ≤ m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨a,b,c⟩ := fraction_spec hk hp
  apply blend_global hk hm he hr hp a b c
  rw [← mul_div_assoc,div_le_iff₀ (add_pos (add_pos hm (hk 0)) (hk 1))]
  exact cost

theorem turnover_balance (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R p) :
    turnoverRate k p*(p 0+p 7) = (k 10+fraction k p*m)*p 7 := by
  have eq := hp.2 7
  norm_num [velocity,envz_field] at eq
  unfold turnoverRate
  linarith only [congrArg (fun z => fraction k p*z) eq,
    congrArg (fun z => z*p 7) (fraction_spec hk hp).2.2]

theorem input_dilution (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    (k 10+m)*p 7 < inputRate k m*p 1 := by
  have eq (i) : velocity k m E R p i = 0 := hp.2 i
  have t := eq 2
  have d := eq 3
  have c := eq 5
  have y := eq 6
  have h := eq 7
  norm_num [velocity,envz_field] at t d c y h
  have e : inputRate k m*p 1 = k 4*p 2 := by
    rw [inputRate,div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (hk 3) (hk 4)) hm).ne']
    linarith only [congrArg (fun z => k 4*z) t]
  linarith only [d,c,y,h,e,mul_pos hm (hp.1 3),mul_pos hm (hp.1 5),mul_pos hm (hp.1 6)]

theorem turnover_input (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    k 1*turnoverRate k p < (k 0+m)*inputRate k m := by
  have u : turnoverRate k p*(p 0+p 7) < inputRate k m*p 1 := by
    rw [turnover_balance hk hp]
    linarith only [input_dilution hk hm hp,
      mul_le_mul_of_nonneg_right (fraction_spec hk hp).2.1 (mul_pos hm (hp.1 7)).le]
  apply lt_of_mul_lt_mul_right _ (add_pos (hp.1 0) (hp.1 7)).le
  linarith only [mul_lt_mul_of_pos_left u (hk 1),
    mul_le_mul_of_nonneg_left (input_loss hk hm hp).2 (input_pos hk hm).le]

theorem capture_input (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : (k 1*k 2+(k 0+m)*inputRate k m)*(k 0+k 1) ≤ k 1*m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  apply turnover_global hk hm he hr hp
  apply le_of_mul_le_mul_left _ (hk 1)
  linarith only [cost,mul_lt_mul_of_pos_right (turnover_input hk hm hp) (add_pos (hk 0) (hk 1))]

theorem capture_ratio (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : k 2*(k 0+k 1) ≤ k 1*m) : Robust.good (k,m,E,R) := by
  have le : inputRate k m ≤ k 2 := by
    rw [inputRate,div_le_iff₀ (add_pos (add_pos (hk 3) (hk 4)) hm)]
    linarith only [mul_pos (hk 2) (hk 3),mul_pos (hk 2) hm]
  apply capture_input hk hm he hr
  linarith only [mul_le_mul_of_nonneg_right cost (add_pos (add_pos hm (hk 0)) (hk 1)).le,
    mul_le_mul_of_nonneg_left le (mul_pos (add_pos (hk 0) hm) (add_pos (hk 0) (hk 1))).le]

#print axioms turnover_global
#print axioms turnover_balance
#print axioms input_dilution
#print axioms turnover_input
#print axioms capture_input
#print axioms capture_ratio
end
end GlobalEnvZ.Width.Radii
