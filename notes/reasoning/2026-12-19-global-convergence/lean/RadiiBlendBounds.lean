import RadiiBlendSupply
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem turnover_bounds (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    turnoverRate k p < min (k 10) (k 8*(serial k m*E)/m) := by
  obtain ⟨q,l,e⟩ := fraction_spec hk hp
  unfold turnoverRate
  apply lt_min
  · linarith only [e,mul_pos q (hk 9),mul_pos q (hk 10)]
  rw [lt_div_iff₀ hm]
  have v : p 6*m < serial k m*E := by
    linarith only [serial_flux hk hm hp,mul_pos (hk 10) (hp.1 7),mul_pos hm (hp.1 7)]
  linarith only [mul_lt_mul_of_pos_left v (hk 8),
    mul_le_mul_of_nonneg_right l (mul_pos (mul_pos (hk 8) (hp.1 6)) hm).le]

theorem supply_sum (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : (k 2+min (k 10) (k 8*(serial k m*E)/m))*(k 0+k 1) ≤ m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  apply turnover_global hk hm he hr hp
  linarith only [cost,mul_lt_mul_of_pos_right (turnover_bounds hk hm hp) (add_pos (hk 0) (hk 1))]

theorem exchange_sum (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : (k 2+k 10)*(k 0+k 1) ≤ m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  apply supply_sum hk hm he hr
  exact (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) _)
    (add_pos (hk 0) (hk 1)).le).trans cost

#print axioms turnover_bounds
#print axioms supply_sum
#print axioms exchange_sum
end
end GlobalEnvZ.Width.Radii
