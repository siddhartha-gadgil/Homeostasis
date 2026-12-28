import NetSlowCoreFluxGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

def resistance (l b p r c : ℝ) := l+b*(p+r+|c|)

theorem bind_loss (hl : 0 < l) (hb : 0 < b) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (pp : 0 ≤ p-c-z) (rr : 0 ≤ r-c-y) :
    resistance l b p r c ≤ 3*(l+b*(p+r-c))+2*b*(|z|+|y|) := by
  unfold resistance
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    have e : 4*c ≤ 2*(p+r)+2*(|z|+|y|) := by
      linarith only [pp,rr,neg_le_abs z,neg_le_abs y]
    linarith only [hl,mul_le_mul_of_nonneg_left e hb.le]
  rw [abs_of_nonpos h]
  linarith only [hl,mul_nonneg hb.le (add_nonneg hp hr),mul_nonpos_of_nonneg_of_nonpos hb.le h,
    mul_nonneg hb.le (add_nonneg (abs_nonneg z) (abs_nonneg y))]

theorem bind_cross (hb : 0 < b) (hp : 0 ≤ p)
    (ha : b*(p+|c|) ≤ a) (z : ℝ) :
    -(c*b*(p-c)*z) ≤ a*|c| *|z| := by
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have e := abs_sub p c
  rw [abs_of_nonneg hp] at e
  linarith only [mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left e hb.le).trans ha) (abs_nonneg c)]

theorem bind_square (c z y : ℝ) :
    10*|c| *(|z|+|y|)+6*|z| *|y| ≤ c^2+53*(z^2+y^2) := by
  have e := sq_nonneg (|c|-5*(|z|+|y|))
  have d := sq_nonneg (|z|-|y|)
  linarith only [e,d,sq_abs c,sq_abs z,sq_abs y]

set_option maxHeartbeats 1000000 in
theorem binding_drift (hl : 0 < l) (hb : 0 < b) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (pp : 0 ≤ p-c-z) (rr : 0 ≤ r-c-y)
    (eq : t = b*((p-c-z)*(r-c-y)-p*r)-l*c) :
    c^2+(6*c/resistance l b p r c)*t ≤ 53*(z^2+y^2) := by
  let D := resistance l b p r c
  have pd : 0 < D := by unfold D resistance; positivity
  have u : b*|c| ≤ D := by unfold D resistance; linarith only [hl,mul_nonneg hb.le (add_nonneg hp hr)]
  have l1 := bind_cross hb hp (show b*(p+|c|) ≤ D by
    unfold D resistance; linarith only [hl,mul_nonneg hb.le hr]) y
  have l2 := bind_cross hb hr (show b*(r+|c|) ≤ D by
    unfold D resistance; linarith only [hl,mul_nonneg hb.le hp]) z
  have l3 : c*b*z*y ≤ D*|z| *|y| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb,mul_comm |c|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u (abs_nonneg _)) (abs_nonneg _)
  have loss : D*c^2 ≤ 3*(l+b*(p+r-c))*c^2+2*D*|c| *(|z|+|y|) := by
    have e : b*c^2 ≤ D*|c| := by
      linarith only [mul_le_mul_of_nonneg_right u (abs_nonneg c),
        congrArg (fun x => b*x) (sq_abs c)]
    have d : D ≤ 3*(l+b*(p+r-c))+2*b*(|z|+|y|) := bind_loss hl hb hp hr pp rr
    linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg c),
      mul_le_mul_of_nonneg_right e (add_nonneg (abs_nonneg z) (abs_nonneg y))]
  change c^2+6*c/D*t ≤ _
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ pd,eq]
  linarith only [loss,l1,l2,l3,mul_le_mul_of_nonneg_left (bind_square c z y) pd.le]

#print axioms binding_drift
end
end GlobalEnvZ.Crossing.Net.SlowCore
