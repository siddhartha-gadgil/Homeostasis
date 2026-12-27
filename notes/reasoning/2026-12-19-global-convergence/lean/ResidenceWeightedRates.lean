import ResidenceWeighted
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def weightDen (k : Fin 11 → ℝ) (m Y : ℝ) :=
  (k 1+m)*(k 9+k 10+m+k 8*Y)+k 0*(k 9+k 10+m)

def productive (k : Fin 11 → ℝ) := k 2*k 4/(k 3+k 4)

theorem weighted_ratios (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) {Y : ℝ} (hy : x 6 ≤ Y) :
    let Q := k 9+k 10+m
    let H := k 8*Y
    let D := weightDen k m Y
    0 < D ∧ (x 0+x 7)/(x 0+x 7+x 1) ≤ k 1*(Q+H)/D ∧
      x 7/(x 0+x 7+x 1) ≤ k 1*H/D := by
  intro Q H D
  have b := hk 1
  have a := hk 0
  have q : 0 < Q := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  have h : 0 < H := mul_pos (hk 8) ((hx.1 6).trans_le hy)
  have d : 0 < D := add_pos (mul_pos (add_pos_of_pos_of_nonneg b hm) (add_pos q h)) (mul_pos a q)
  have g := hx.2 7
  have f := hx.2 0
  norm_num [envz_field] at g f
  have eq : k 1*x 1 = k 0*x 0+m*(x 0+x 7) := by linarith only [f,g]
  have e : Q*x 7 ≤ H*x 0 := by
    unfold Q H
    linarith only [g,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (hk 8).le) (hx.1 0).le]
  have p := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  refine ⟨d,?_,?_⟩
  · rw [div_le_div_iff₀ p d]
    change _*((k 1+m)*(Q+H)+k 0*Q) ≤ _
    linarith only [mul_le_mul_of_nonneg_left e a.le,congrArg (fun u => (Q+H)*u) eq]
  rw [div_le_div_iff₀ p d]
  change _*((k 1+m)*(Q+H)+k 0*Q) ≤ _
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ k 1+m+k 0 by positivity),
    congrArg (fun u => H*u) eq]

theorem weighted_rates (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {g Y : ℝ} (hg : 0 ≤ g) (meas : 8*(1+g)*E ≤ min (x 4) (x 6)) (hy : x 6 ≤ Y)
    (ha : productive k*(k 9+k 10+m+k 8*Y) ≤ g*weightDen k m Y)
    (hθ : k 1*(k 8*Y)*(ceiling (k 2) (k 3) (k 4) (k 7)-k 9) ≤
      g*(k 9+k 10)*weightDen k m Y) : Cut.ClassGlobal k m E R := by
  obtain ⟨d,h,t⟩ := weighted_ratios hk hm hx hy
  apply weighted_global hk hm he hx tx hg meas (Or.inr h) t
  · have b := hk 1
    have v := add_pos (hk 3) (hk 4)
    unfold Sensor.ratio
    unfold productive at ha
    field_simp at ha ⊢
    linarith only [ha]
  rw [← sub_le_iff_le_add,← mul_sub,div_mul_eq_mul_div,div_le_iff₀ d]
  exact hθ

#print axioms weighted_ratios
#print axioms weighted_rates
end
end GlobalEnvZ.Residence
