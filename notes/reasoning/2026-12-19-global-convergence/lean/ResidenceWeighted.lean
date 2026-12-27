import ResidenceWeightedPeak
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem weighted_budget {q : Chain} {O g γ θ : ℝ} (l : Potential q O)
    (ho : 0 ≤ O) (ho' : O ≤ q.K) (hg : 0 ≤ g) (hc : 0 ≤ γ) (ht : 0 ≤ θ)
    (a : γ*competition q ≤ g)
    (e : θ*ceiling q.C q.D q.F q.J ≤ g*q.K+θ*(q.K-O)) :
    γ*l.a+θ*l.extra ≤ g := by
  let ν := ceiling q.C q.D q.F q.J
  obtain ⟨p,r,b⟩ := branch_budget l ho
  have hK := q.hK
  have h : ν*θ*l.extra ≤ g*l.rate := by
    unfold Potential.extra
    rw [mul_max_of_nonneg _ _ (mul_nonneg p.le ht),mul_zero]
    refine max_le (mul_nonneg hg l.nonneg) ?_
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hK]
    linarith only [mul_le_mul_of_nonneg_right e l.nonneg,
      mul_nonneg (mul_nonneg ht (sub_nonneg.mpr r)) (sub_nonneg.mpr ho')]
  apply le_of_mul_le_mul_left _ p
  unfold ν at h
  linarith only [h,mul_le_mul_of_nonneg_left b hc,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr r)]

theorem weighted_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {g γ θ : ℝ} (hg : 0 ≤ g) (meas : 8*(1+g)*E ≤ min (x 4) (x 6))
    (hc : γ = 1/2 ∨ (x 0+x 7)/(x 0+x 7+x 1) ≤ γ)
    (ht : x 7/(x 0+x 7+x 1) ≤ θ)
    (a : γ*Sensor.ratio k ≤ g)
    (e : θ*ceiling (k 2) (k 3) (k 4) (k 7) ≤ g*(k 9+k 10)+θ*k 9) :
    Cut.ClassGlobal k m E R := by
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have cut : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have xx := add_pos (hx.1 0) (hx.1 7)
  have z := add_pos xx (hx.1 1)
  have d : x 0+x 7+x 1 ≤ E := by linarith only [t,hx.1 2,hx.1 3,hx.1 5]
  have pt := (div_pos (hx.1 7) z).le.trans ht
  have ph := ((div_le_iff₀ z).mp ht).trans (mul_le_mul_of_nonneg_left d pt)
  have pc : 0 ≤ γ := hc.elim (by intro h; rw [h]; norm_num) (fun h => (div_pos xx z).le.trans h)
  have px : x 0+x 7 ≤ 2*γ*E := by
    rcases hc with h|h
    · rw [h]; linarith [hx.1 1]
    linarith only [(div_le_iff₀ z).mp h,mul_le_mul_of_nonneg_left d pc,xx]
  obtain ⟨r,y⟩ := le_min_iff.mp meas
  have pa : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  obtain ⟨l⟩ := occupied_potential k m E R x hk hm hx (by
    change Sensor.ratio k*(x 0+x 7) ≤ x 6
    linarith only [y,he,mul_nonneg hg he.le,mul_le_mul_of_nonneg_left px pa.le,
      mul_le_mul_of_nonneg_right a he.le])
  have cost : γ*l.a+θ*l.extra ≤ g := by
    apply weighted_budget l (hk 10).le (le_add_of_nonneg_left (hk 9).le) hg pc pt a
    simp only [freeze,add_sub_cancel_right]
    exact e
  have h₁ := (l.bounds (hk 10).le).1
  have h₂ : 0 ≤ l.extra := le_max_left _ _
  have hr : x 6+E ≤ R := by linarith [hx.1 5,hx.1 7,mul_nonneg hg he.le]
  apply twin_global hk hm he hx tx l ((1+2*g)*E)
    (by linarith [mul_nonneg hg he.le]) _ _ (by linarith) (by linarith)
  · right; left; right
    rcases hc with h|h
    · right
      rw [h] at cost
      linarith only [mul_le_mul_of_nonneg_right cost he.le,mul_le_mul_of_nonneg_left ph h₂]
    left
    have bound := ((div_le_iff₀ z).mp h).trans (mul_le_mul_of_nonneg_left d pc)
    linarith only [mul_le_mul_of_nonneg_right cost he.le,mul_le_mul_of_nonneg_left ph h₂,
      mul_le_mul_of_nonneg_left bound h₁]
  intro S hS hb v hv
  have p := (weighted_peak g hg k m E R γ θ x hk hm he hx tx l y hr hc ht cost S hS hb v hv).2
  linarith only [p,mul_le_mul_of_nonneg_right cost he.le]

#print axioms weighted_budget
#print axioms weighted_global
end
end GlobalEnvZ.Residence
