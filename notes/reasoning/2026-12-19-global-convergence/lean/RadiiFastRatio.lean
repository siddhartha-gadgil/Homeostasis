import RadiiFastGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem exit_ratio (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    {w : ℝ} (nw : 0 ≤ w) (wm : w ≤ m)
    (wc : w ≤ k 2*(1-k 4/(k 3+k 4+w)))
    (cost : penalty k (k 4/(k 3+k 4+w))*(k 2*k 4/(k 3+k 4+w)) ≤ k 1*m) :
    Robust.good (k,m,E,R) := by
  have d := add_pos (hk 3) (hk 4)
  have u := add_pos_of_pos_of_nonneg d nw
  have pb := div_pos (hk 4) u
  have ub : k 4/(k 3+k 4+w) ≤ 1 :=
    (div_le_one u).mpr (by linarith only [hk 3,nw])
  apply order_free hk hm he hr pb ub
  · linarith only [mul_le_mul_of_nonneg_left wc pb.le,div_mul_cancel₀ (k 4) u.ne']
  · have v : inputRate k m ≤ k 2*k 4/(k 3+k 4+w) :=
      div_le_div_of_nonneg_left (mul_pos (hk 2) (hk 4)).le u (by linarith only [wm])
    exact (mul_le_mul_of_nonneg_left v (penalty_pos hk ub).le).trans cost
  rw [div_mul_eq_mul_div,mul_comm (k 4) (k 2)]
  exact cost

theorem productive_unordered (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : (k 0+k 1+2*(k 3/(k 3+k 4))*k 1)*(k 2*k 4/(k 3+k 4)) ≤ k 1*m) :
    Robust.good (k,m,E,R) := by
  have d := add_pos (hk 3) (hk 4)
  have e : 1-k 4/(k 3+k 4) = k 3/(k 3+k 4) := by field_simp; ring
  apply exit_ratio hk hm he hr (le_refl 0) hm.le
  · rw [add_zero,e]
    exact (mul_pos (hk 2) (div_pos (hk 3) d)).le
  rw [penalty,add_zero,e]
  exact cost

theorem diluted_unordered (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (wc : m ≤ k 2*(1-k 4/(k 3+k 4+m)))
    (cost : penalty k (k 4/(k 3+k 4+m))*inputRate k m ≤ k 1*m) :
    Robust.good (k,m,E,R) :=
  exit_ratio hk hm he hr hm.le le_rfl wc cost

#print axioms exit_ratio
#print axioms productive_unordered
#print axioms diluted_unordered
end
end GlobalEnvZ.Width.Radii
