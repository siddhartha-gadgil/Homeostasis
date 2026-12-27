import RadiiTurnover
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

def inputRate (k : Nine.Rates) (m : ℝ) := k 2*k 4/(k 3+k 4+m)

theorem input_pos (hk : ∀ i, 0 < k i) (hm : 0 < m) : 0 < inputRate k m := by
  have := hk 2
  have := hk 3
  have := hk 4
  unfold inputRate
  positivity

theorem input_le (hk : ∀ i, 0 < k i) (hm : 0 < m) : delivery k m ≤ inputRate k m := by
  have c := hk 2
  have g := hk 3
  have f := hk 4
  exact div_le_div_of_nonneg_left (mul_pos c f).le (by positivity : 0 < k 3+k 4+m)
    (by linarith : k 3+k 4+m ≤ k 2+k 3+k 4+m)

theorem input_loss (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    k 10*p 7 < inputRate k m*p 1 ∧ k 1*p 1 ≤ (k 0+m)*(p 0+p 7) := by
  have q (i) : velocity k m E R p i = 0 := hp.2 i
  have h0 := q 0
  have h2 := q 2
  have h3 := q 3
  have h5 := q 5
  have h6 := q 6
  have h7 := q 7
  norm_num [velocity,envz_field] at h0 h2 h3 h5 h6 h7
  have e : inputRate k m*p 1 = k 4*p 2 := by
    rw [inputRate,div_mul_eq_mul_div,div_eq_iff (add_pos (add_pos (hk 3) (hk 4)) hm).ne']
    linarith only [congrArg (fun z => k 4*z) h2]
  constructor
  · linarith only [h3,h5,h6,h7,e,mul_pos hm (hp.1 3),mul_pos hm (hp.1 5),
      mul_pos hm (hp.1 6),mul_pos hm (hp.1 7)]
  linarith only [h0,h7,mul_pos (hk 0) (hp.1 7)]

theorem safe_of_load (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (cap : m*M ≤ k 10)
    (load : k 10*p 7 < m*M*(p 0+p 7)) : Safe k m M (k 8*p 6) := by
  have e : velocity k m E R p 7 = 0 := hp.2 7
  norm_num [velocity,envz_field] at e
  have pn := add_pos (add_pos (hk 9) (hk 10)) hm
  have u : k 10*(k 8*p 6) < m*M*(k 9+k 10+m+k 8*p 6) := by
    apply lt_of_mul_lt_mul_left _ (hp.1 0).le
    linarith only [congrArg (fun z => k 10*z) e,congrArg (fun z => m*M*z) e,
      mul_lt_mul_of_pos_left load pn]
  have o := hk 10
  rw [Safe,slack,min_eq_right ((div_le_one o).mpr cap)]
  field_simp
  linarith only [u]

theorem supply_guard (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (cap : m*M ≤ k 10)
    (slow : (k 0+m)*inputRate k m ≤ k 1*(m*M)) : Safe k m M (k 8*p 6) := by
  obtain ⟨loss,adp⟩ := input_loss hk hm hp
  apply safe_of_load hk hm hp cap
  apply lt_of_mul_lt_mul_left _ (hk 1).le
  linarith only [mul_lt_mul_of_pos_left loss (hk 1),
    mul_le_mul_of_nonneg_right slow (add_pos (hp.1 0) (hp.1 7)).le,
    mul_le_mul_of_nonneg_left adp (input_pos hk hm).le]

#print axioms input_loss
#print axioms safe_of_load
#print axioms supply_guard
end
end GlobalEnvZ.Width.Radii
