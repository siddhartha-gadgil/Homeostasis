import ResidenceRates
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


theorem order_test (k : Fin 11 → ℝ) (E R f : ℝ) (hk : ∀ i, 0 < k i)
    (hs : 0 ≤ f*R-E) (hr : 0 < (1-f)*R)
    (ha : Sensor.ratio k ≤ 1)
    (release : k 0*(k 9+k 10) ≤ (k 10+2*k 9)*(k 9+k 10+k 8*(f*R-E))) : test k E R f := by
  let K := k 9+k 10
  have kp : 0 < K := add_pos (hk 9) (hk 10)
  have p : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have b : 1 ≤ 1 / Sensor.ratio k := (le_div_iff₀ p).mpr (by simpa)
  have gain : K+k 9 ≤ (2*K+k 9)*(1/Sensor.ratio k)-K := by
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*K+k 9 by linarith [hk 9])]
  have H := mul_nonneg (hk 8).le hs
  have t : 0 ≤ (k 2+k 3+k 4)/(k 2*k 4)+1/k 7 :=
    (add_pos (div_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) (mul_pos (hk 2) (hk 4)))
      (one_div_pos.mpr (hk 7))).le
  have w := (div_pos (add_pos (hk 7) (hk 6)) (mul_pos (hk 7) (mul_pos (hk 5) hr))).le
  apply le_add_of_nonneg_of_le (add_nonneg (mul_nonneg
    (show 0 ≤ 2*K+k 9 by linarith [hk 9]) t) (mul_nonneg (hk 9).le w))
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos (hk 0) kp),one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right gain (add_nonneg kp.le H))
  unfold K; linarith only [release]

theorem ordering (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 1/5 ≤ f) (hi : f ≤ 3/10)
    (ha : k 2*k 4 ≤ k 1*(k 3+k 4))
    (release : k 0*(k 9+k 10) ≤ (k 10+2*k 9)*(k 9+k 10+k 8*(f*R-E))) : Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have a : Sensor.ratio k ≤ 1 := (div_le_one (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))).mpr ha
  apply combined k m E R f x hk hm hE hx tx hR hf lo hi (a.trans (by norm_num))
  apply order_test k E R f hk _ _ a release
  · linarith [mul_le_mul_of_nonneg_right lo hr.le]
  · exact mul_pos (by linarith) hr

theorem simple (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 1/5 ≤ f) (hi : f ≤ 3/10)
    (ha : k 2*k 4 ≤ k 1*(k 3+k 4))
    (release : k 0 ≤ k 10+2*k 9) : Cut.ClassGlobal k m E R := by
  apply ordering k m E R f x hk hm hE hx tx hR hf lo hi ha
  have hr : 0 < R := by linarith
  have g : 0 ≤ f*R-E := by linarith [mul_le_mul_of_nonneg_right lo hr.le]
  exact mul_le_mul release (le_add_of_nonneg_right (mul_nonneg (hk 8).le g))
    (add_pos (hk 9) (hk 10)).le ((hk 0).le.trans release)

#print axioms ordering
#print axioms simple
end
end GlobalEnvZ.Residence
