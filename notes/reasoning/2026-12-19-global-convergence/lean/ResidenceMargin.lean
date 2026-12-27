import ResidenceStimulated
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

/-- Arbitrary sensor occupancy and catalytic removal flux. -/
theorem stimulated_centered (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 0.24 ≤ f) (hf₁ : f ≤ 3 / 10)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (z : ℝ) (hz : 0 ≤ z)
    (hupp : ∀ S, Core k m E R S →
      (m = 0 → ∀ u ∈ S, l.W u < R + E) → ∀ y ∈ S, l.L y ≤ z * E)
    (hw : Width l x E ((1 + z - 2 * z * (max 0 (x 7 - E / 2) / E)) * E))
    (hboth : z ≤ 2.4 ∧ l.rate * x 3 / x 4 ≤ 1 / 4 * (2.4 - z) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have lo := mul_le_mul_of_nonneg_right hf₀ hr.le
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨ρ,Y,a,b,n,t,g⟩ := cover E R (x 6) (x 4) (x 7) (hx.1 7).le hE hR
    (by linarith) (by linarith) (by linarith)
  obtain ⟨hz',htr⟩ := hboth
  obtain ⟨h₁,h₂,h₃,h₄,hs⟩ := band_gain E R (x 6) (x 4) (x 7) ρ Y a b n t z
    hE (hx.1 6) (hx.1 4) hh hz hz' g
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
  apply from_endpoints k m E R ρ x hk hm hE hr hx tx l g.pool g.low g.high
    ((1+z)*E) (fun S hS hb y hy => by linarith only [hupp S hS hb y hy])
  intro Z _ _ _ _ y ty _ hy
  have hρ := g.low
  exact endpoint_share k m E R _ x hk hm hE hx tx l hj y ty _ _ _ h₁ h₂ h₃ h₄
    1.012 _ ((1+z)*E + ρ*E) ((1+z)*E + E) (by norm_num)
    (by positivity) (by positivity) hw hy hs

/-- Arbitrary sensor occupancy and catalytic removal flux. -/
theorem stimulated_share (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 0.24 ≤ f) (hf₁ : f ≤ 3 / 10)
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hboth : l.a + l.extra ≤ 2.4 ∧ l.rate * x 3 / x 4 ≤ 1 / 4 * (2.4 - (l.a + l.extra)) *
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)) :
    Cut.ClassGlobal k m E R := by
  let z := l.a + l.extra
  have hz : 0 ≤ z := add_nonneg (l.bounds (hk 10).le).1 (le_max_left _ _)
  have hw : Width l x E ((1+z-2*z*(max 0 (x 7 - E/2) / E))*E) := by
    rcases le_total (x 7 - E/2) 0 with h|h
    · left
      simp [max_eq_left h,z,add_assoc]
    right; right
    rw [max_eq_right h,sub_mul,mul_assoc (2*z),div_mul_cancel₀ _ hE.ne']
    unfold z
    linarith only [mul_nonneg (l.bounds (hk 10).le).1 (hx.1 0).le]
  apply stimulated_centered k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ l z hz _ hw hboth
  exact fun _ h _ y hy => (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    y (h.nonneg _ hy) (h.totals _ hy)).2.1

#print axioms stimulated_share
end
end GlobalEnvZ.Residence
