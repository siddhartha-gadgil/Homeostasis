import ResidenceCredit
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


def test (k : Fin 11 → ℝ) (E R f : ℝ) : Prop :=
  let K := k 9+k 10
  let β := 1 / Sensor.ratio k
  let T := (k 2+k 3+k 4)/(k 2*k 4)+1/k 7
  let W := (k 7+k 6)/(k 7*(k 5*((1-f)*R)))
  let S := (K+k 8*(f*R-E))/(k 0*K)
  1 ≤ (2*K+k 9)*T+k 9*W+((2*K+k 9)*β-K)*S

theorem combined (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 1/5 ≤ f) (hi : f ≤ 3/10)
    (ha : Sensor.ratio k ≤ 2) (ht : test k E R f) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have ht' : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have low := mul_le_mul_of_nonneg_right lo hr.le
  have high := mul_le_mul_of_nonneg_right hi hr.le
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (by change Sensor.ratio k * E ≤ x 6; linarith [mul_le_mul_of_nonneg_right ha hE.le])
  let q := freeze k x hk hx.1
  have cp : 0 < competition q := div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF))
  have hb : 1 ≤ 2*(1/competition q) := by
    rw [← mul_div_assoc,le_div_iff₀ cp,one_mul,mul_one]; exact ha
  have hk' : q.K = k 9+k 10 := rfl
  have tw : (k 7+k 6)/(k 7*(k 5*((1-f)*R))) ≤ waiting q := by
    apply div_le_div_of_nonneg_left (add_pos (hk 7) (hk 6)).le
      (mul_pos (hk 7) (mul_pos (hk 5) (hx.1 4)))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith only [hf,ht',hx.1 5]) (hk 5).le) (hk 7).le
  have ts : (q.K+k 8*(f*R-E))/(q.A*q.K) ≤ (q.K+q.H)/(q.A*q.K) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show f*R-E ≤ x 6 by linarith) (hk 8).le))
      (mul_pos q.hA q.hK).le
  have slack : 0 ≤ (2*q.K+k 9)*(1/competition q)-q.K := by
    linarith only [mul_le_mul_of_nonneg_left hb q.hK.le,mul_pos (hk 9) (one_div_pos.mpr cp)]
  obtain ⟨eq,t,a⟩ := accounting l
  have tp := add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF) (mul_pos q.hC q.hF))
    (one_div_pos.mpr q.hJ)
  have pp := div_pos (mul_pos q.hH (hk 10)) (mul_pos q.hA q.hK)
  apply share_global k m E R f x hk hm hE hx tx hR hf lo hi l
  apply share_of_width k m E R x hk hm hx l _ _ (by linarith)
  rw [show 1+l.p-l.rate/k 7 = l.rate*waiting q from eq]
  apply credit q.hK (hk 9).le (show 0 < cycle q from tp).le pp.le hb l.nonneg
    (l.bounds (hk 10).le).1 t a
  · rw [hk',add_sub_cancel_left]; rfl
  exact le_trans ht (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left tw (hk 9).le))
    (mul_le_mul_of_nonneg_left ts slack))

#print axioms combined
end
end GlobalEnvZ.Residence
