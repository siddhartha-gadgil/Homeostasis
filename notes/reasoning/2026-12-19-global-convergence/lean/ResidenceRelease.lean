import ResidenceFlux
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

theorem release_flux (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (M : ℝ) (hM : 0 < M) (hT : 1 ≤ M*delay k)
    (exit : M ≤ k 9+k 10) (bound : M*(x 0+x 7)+k 10*x 7 ≤ k 0*x 0) :
    Cut.ClassGlobal k m E R := by
  have growth := supply_floor k m E R f x hk hm hE hx tx hR hf lo M hM hT
  have bal := hx.2 7
  norm_num [envz_field] at bal
  apply observed k m E R f x hk hm hE hx tx hR hf lo hi M hM hT (x 6) le_rfl
  exact flux_budget (hx.1 0) (hx.1 7) (hk 10) hM exit (le_add_of_nonneg_left (hk 9).le)
    growth bound (by linarith only [bal])

theorem step_delay (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i)
    (M : ℝ) (step : M = k 4 ∨ M = k 7) : 0 < M ∧ 1 ≤ M*delay k := by
  rcases step with rfl|rfl
  · refine ⟨hk 4,?_⟩
    unfold delay
    rw [mul_add,← mul_div_assoc]
    have hp : 1 ≤ k 4*(k 2+k 3+k 4)/(k 2*k 4) := by
      rw [le_div_iff₀ (mul_pos (hk 2) (hk 4))]
      linarith only [mul_pos (hk 4) (hk 3),sq_nonneg (k 4)]
    exact hp.trans (le_add_of_nonneg_right (mul_pos (hk 4) (one_div_pos.mpr (hk 7))).le)
  refine ⟨hk 7,?_⟩
  unfold delay
  rw [mul_add,mul_one_div,div_self (hk 7).ne']
  exact le_add_of_nonneg_left (mul_pos (hk 7) (div_pos (add_pos (add_pos (hk 2) (hk 3))
    (hk 4)) (mul_pos (hk 2) (hk 4)))).le

theorem half_stock (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (M : ℝ) (step : M = k 4 ∨ M = k 7)
    (exit : M ≤ k 9+k 10) (release : 2*M+k 10 ≤ k 0) (occ : x 7 ≤ x 0) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨a,b⟩ := step_delay k hk M step
  apply release_flux k m E R f x hk hm hE hx tx hR hf lo hi M a b exit
  linarith only [mul_le_mul_of_nonneg_right release (hx.1 0).le,
    mul_le_mul_of_nonneg_left occ (add_pos a (hk 10)).le]

#print axioms release_flux
#print axioms step_delay
#print axioms half_stock
end
end GlobalEnvZ.Residence
