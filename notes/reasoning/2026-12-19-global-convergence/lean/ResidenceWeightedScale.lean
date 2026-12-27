import ResidenceWeightedShift
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem shift_ceiling {C D F J t : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hf : 0 < F) (hj : 0 < J) (ht : 0 < t) (hu : t ≤ 1) :
    t*ceiling C D F J ≤ ceiling (t*C) D F J := by
  unfold ceiling
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos hc hj).le,
    mul_le_mul_of_nonneg_right hu (mul_pos hc hf).le]

theorem shift_factors {s : ℝ} (hk : ∀ i, 0 < k i)
    (hx : Growth.PositiveSteady k m E R x) (hu : s ≤ 1) :
    let l := shiftRates k x m s
    let t := x 1/freed x s
    0 < t ∧ t ≤ 1 ∧ l 1 = t*k 1 ∧ productive l = t*productive k ∧
      Sensor.ratio l = Sensor.ratio k ∧
      t*ceiling (k 2) (k 3) (k 4) (k 7) ≤ ceiling (l 2) (l 3) (l 4) (l 7) := by
  intro l t
  have e : x 1 ≤ freed x s := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hu) (hx.1 0).le)
  have f := (hx.1 1).trans_le e
  have p : 0 < t := div_pos (hx.1 1) f
  have r : t ≤ 1 := (div_le_one f).mpr e
  have b : l 1 = t*k 1 := by change k 1*x 1/freed x s = _; unfold t; ring
  have c : l 2 = t*k 2 := by change k 2*x 1/freed x s = _; unfold t; ring
  refine ⟨p,r,b,?_,?_,?_⟩
  · unfold productive
    rw [c]
    change t*k 2*k 4/(k 3+k 4) = _
    ring
  · unfold Sensor.ratio
    rw [b,c]
    change t*k 2*k 4/(t*k 1*(k 3+k 4)) = _
    rw [mul_assoc,mul_assoc,mul_div_mul_left _ _ p.ne']
  rw [c]
  exact shift_ceiling (hk 2) (hk 3) (hk 4) (hk 7) p r

theorem shift_release {A B K W H q m t s : ℝ} (pk : 0 < K) (pa : 0 < A) (pw : 0 < W)
    (ph : 0 < H) (pm : 0 ≤ m) (ps : 0 < s) (us : s ≤ 1) (pt : 0 < t) (ut : t ≤ 1)
    (rel : 2*q*(W+H) ≤ (B+m)*(W+H)+A*W) (exit : t*B ≤ K) :
    2*(t*q)*(W+H/s) ≤ (t*B+m)*(W+H/s)+((A+m*(1-s))/s)*W ∧
    t*B*(H/s) ≤ K*(W+H/s) := by
  constructor
  · have h : (2*q-B-m)*(W+H) ≤ A*W := by linarith only [rel]
    have h' : t*(2*q-B-m) ≤ A*W/(W+H) := by
      have h₀ := (le_div_iff₀ (add_pos pw ph)).mpr h
      exact (mul_le_mul_of_nonneg_left h₀ pt.le).trans
        (mul_le_of_le_one_left (by positivity) ut)
    have c : s*W+H ≤ W+H := by linarith only [mul_le_mul_of_nonneg_right us pw.le]
    have h₁ := (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ s*W+H)).trans
      ((mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ A*W/(W+H))).trans_eq
        (div_mul_cancel₀ _ (add_pos pw ph).ne'))
    field_simp
    linarith only [h₁,mul_nonneg pm (mul_nonneg (sub_nonneg.mpr us) pw.le),
      mul_nonneg (mul_nonneg pm (sub_nonneg.mpr ut)) (show 0 ≤ s*W+H by positivity)]
  exact mul_le_mul exit (le_add_of_nonneg_left pw.le) (by positivity) (by positivity)

#print axioms shift_ceiling
#print axioms shift_factors
#print axioms shift_release
end
end GlobalEnvZ.Residence
