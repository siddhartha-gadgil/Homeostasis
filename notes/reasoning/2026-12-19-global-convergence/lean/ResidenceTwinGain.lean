import ResidenceLoadShare
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem twin_gain {B D r y : ℝ} (he : 0 < E) (hb : E ≤ B) (hd : 4*(B+E) ≤ D)
    (hy : D ≤ y) (hr : D ≤ r) (tot : y+r ≤ R) :
    let j := (y+E)/(y+E+r)
    (1/y)^2 + (1/D)^2 ≤ (1.415/D)^2 ∧
    1.012*loopGain (1/y) (1/D) (1.415/D) j B E (B+(y+E)/R*E) (B+E) < 1 := by
  intro j
  have pd : 0 < D := by linarith
  have py := pd.trans_le hy
  have pr := pd.trans_le hr
  have pR := (add_pos py pr).trans_le tot
  have pj : (y+E)/R ≤ 1 := (div_le_one pR).mpr (by linarith)
  have a : D*(1/y) ≤ 1 := by rw [mul_one_div]; exact (div_le_one py).mpr hy
  have aj : D*(1/y)*j ≤ 0.53 := by
    unfold j
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hy (add_pos py he).le,
      mul_le_mul_of_nonneg_left hr py.le,
      mul_le_mul_of_nonneg_right (show 8*E ≤ y by linarith) pd.le,
      mul_le_mul_of_nonneg_right hy py.le,mul_pos py pd]
  constructor
  · have b : 1/y ≤ 1/D := one_div_le_one_div_of_le pd hy
    apply le_trans (add_le_add (pow_le_pow_left₀ (by positivity) b 2) le_rfl)
    field_simp
    norm_num
  apply lt_of_mul_lt_mul_left _ pd.le
  unfold loopGain
  have e : D*(1/D) = 1 := mul_one_div_cancel pd.ne'
  have f : D*(1.415/D) = 1.415 := mul_div_cancel₀ _ pd.ne'
  have bb := he.trans_le hb
  have v := mul_le_mul_of_nonneg_right aj (show 0 ≤ E/2+(B+E) by positivity)
  have u := congrArg (fun t => t*((B+E)/2+(B+E)+E/2)) e
  have w := congrArg (fun t => t*(B+(y+E)/R*E)) f
  rcases le_total y (2*r) with small|large
  · have j7 : (y+E)/R ≤ 0.72 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith only [u,v,w,he,hb,hd,mul_le_mul_of_nonneg_right a bb.le,
      mul_le_mul_of_nonneg_right j7 he.le]
  have a2 : D*(1/y) ≤ 0.5 := by
    rw [mul_one_div,div_le_iff₀ py]
    linarith
  linarith only [u,v,w,he,hb,hd,mul_le_mul_of_nonneg_right a2 bb.le,
    mul_le_mul_of_nonneg_right pj he.le]

#print axioms twin_gain
end
end GlobalEnvZ.Residence
