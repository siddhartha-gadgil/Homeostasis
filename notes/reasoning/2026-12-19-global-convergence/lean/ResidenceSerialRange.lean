import ResidenceSerial
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def lag (k : Fin 11 → ℝ) (m : ℝ) := m*(k 3+k 4+m)/(k 2*k 4)
def spanTime (k : Fin 11 → ℝ) (m : ℝ) := lag k m + m/k 4
def atpTime (k : Fin 11 → ℝ) (m : ℝ) := m*((k 2+k 3+k 4)/(k 2*k 4))

theorem span_identity (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    x 1 = lag k m*(k 4*x 2/m) ∧ x 1+x 2 = spanTime k m*(k 4*x 2/m) := by
  have a := hx.2 2
  norm_num [envz_field] at a
  have c := hk 2
  have f := hk 4
  have z : x 1 = lag k m*(k 4*x 2/m) := by
    unfold lag
    field_simp
    linarith only [a]
  refine ⟨z,?_⟩
  rw [spanTime,add_mul,← z]
  field_simp

theorem span_range (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    atpTime k m < spanTime k m ∧ spanTime k m < travel (atpTime k m) := by
  have c := hk 2
  have f := hk 4
  have d := hk 3
  have eq : spanTime k m = atpTime k m + m^2/(k 2*k 4) := by
    unfold spanTime lag atpTime
    field_simp
    ring
  rw [eq]
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  rw [travel,add_lt_add_iff_left]
  unfold atpTime
  field_simp
  linarith only [sq_nonneg (k 2-k 4),mul_pos d (show 0 < 2*k 2+k 3+2*k 4 by positivity)]

theorem span_reading {b c : Panel} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (id : Identified k m x (panel E R x) b c) :
    panelTime (panel E R x) b c = spanTime k m := by
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
  have d := hx.2 3
  have e := hx.2 5
  norm_num [envz_field] at d e
  have f : x 6+x 7+k 10/m*x 7+x 3+x 5 = k 4*x 2/m := by
    field_simp
    linarith only [flux hx,d,e]
  rw [panelTime,id.exit,id.donor,id.adp]
  change (E-x 0-x 7-x 3-x 5)/(x 6+x 7+k 10/m*x 7+x 3+x 5) = _
  rw [f,show E-x 0-x 7-x 3-x 5 = x 1+x 2 by linarith only [tx],
    div_eq_iff (div_pos (mul_pos (hk 4) (hx.1 2)) hm).ne']
  exact (span_identity hk hm hx).2

theorem serial_data {b c : Panel} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (id : Identified k m x (panel E R x) b c) :
    transferTime (panel E R x) b = m/k 7 ∧
    panelTime (panel E R x) b c < travel (m*((k 2+k 3+k 4)/(k 2*k 4))) := by
  have j : x 6+x 7+k 10/m*x 7 = k 7*x 5/m := by
    field_simp
    linarith only [flux hx]
  rw [transferTime,id.exit,span_reading hk hm hx id]
  refine ⟨?_,(span_range hk hm).2⟩
  change x 5/(x 6+x 7+k 10/m*x 7) = _
  rw [j]
  have hp := hx.1 5
  have hj := hk 7
  field_simp

#print axioms serial_data
#print axioms span_identity
#print axioms span_range
#print axioms span_reading
end
end GlobalEnvZ.Residence
