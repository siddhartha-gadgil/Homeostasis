import ResidenceCredit
import LeanTheory.Design.EnvZScaledWidth
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

theorem stimulated_share (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 0.24 ≤ f) (hf₁ : f ≤ 3 / 10)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hboth : l.a + l.extra ≤ 2.4 ∧ l.rate * x 3 / x 4 ≤ 1 / 4 * (2.4 - (l.a + l.extra)) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hp : R ≤ x 4+x 6+x 7+E := by linarith
  apply scaled_endpoints k m E R E 2.4 x hk hm hE hr hx tx le_rfl
    (ScaledShare.sucrose E R _ _ _ (hx.1 7).le hE hR (by linarith) (by linarith) hp) l
  dsimp only
  rw [mul_div_cancel_right₀ _ hE.ne']
  let z := l.a + l.extra
  obtain ⟨hz',htr⟩ := hboth
  let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
  let v := l.rate * x 3 / x 4
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hj : v / (m+u+v) ≤ 1/4*(2.4-z) := by
    apply (div_le_iff₀ (by positivity : 0 < m+u+v)).mpr
    apply le_trans htr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hz'))
  exact ⟨hz',hj⟩

#print axioms stimulated_share
end
end GlobalEnvZ.Residence
