import NetJointStockFlux
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

def loss (k : Nine.Rates) :=
  let f := k 10/(2*k 9)
  (1+f)/f+2/k 10*(1+f)

theorem product {P : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (bound : ∀ z ∈ S, k 7*z 5 ≤ P) (hs : Core k m E R S) (hx : x ∈ S)
    (mn : ∀ z ∈ S, x 0 ≤ z 0) (sm : k 8*x 0 ≤ 1) :
    k 8*x 0*x 6 ≤ loss k*P := by
  let f := k 10/(2*k 9)
  have pn := hk 9
  have po := hk 10
  have pf : 0 < f := by unfold f; positivity
  have pu := add_pos zero_lt_one pf
  obtain ⟨z,hz,le,eq⟩ := regulate hk hm bound hs hx pf (by unfold f; field_simp)
  have hn := hs.nonneg z hz
  have p := hk 8
  have val := mul_nonneg p.le (hs.nonneg x hx 0)
  have upper : k 8*x 0*z 6 ≤ (1+f)/f*P := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mn z hz) p.le) (hn 6))
    rw [div_mul_eq_mul_div,le_div_iff₀ pf]
    linarith only [eq,mul_nonneg po.le (hn 7)]
  have h7 : z 7 ≤ 2/k 10*((1+f)*P) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ po]
    linarith only [eq,mul_nonneg (mul_nonneg (mul_pos pf p).le (hn 0)) (hn 6)]
  have y : x 6 ≤ z 6+z 7 := by
    apply le_of_mul_le_mul_left _ pu
    linarith only [le,mul_nonneg pf.le (hn 7)]
  change _ ≤ ((1+f)/f+2/k 10*(1+f))*P
  linarith only [mul_le_mul_of_nonneg_left y val,upper,h7,mul_le_mul_of_nonneg_right sm (hn 7)]

theorem supply {P q : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (one : q ≤ 1) (cap : (k 1+k 2+1)*((k 0+1)*q + loss k*(k 8*P)) ≤ k 8*k 1*(m*E))
    (hs : Core k m E R S) (bound : ∀ z ∈ S, k 7*z 5 ≤ P) (hx : x ∈ S) : q ≤ k 8*x 0+m := by
  by_contra! h
  have sm : m ≤ 1 := by linarith [mul_nonneg (hk 8).le (hs.nonneg x hx 0)]
  obtain ⟨a,ha,mn⟩ := hs.compact.exists_isMinOn ⟨x,hx⟩ (continuous_apply 0).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift a ha
  have loc : IsLocalMin (fun t => w t 0) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mn (cl t)
  have da := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dw 0) 0)
  rw [hw] at da
  obtain ⟨z,hz,za,dz⟩ := AllCapture.minimum hs ha 1
  simp [velocity,envz_field] at da dz
  have na := hs.nonneg a ha
  have nz := hs.nonneg z hz
  have c := add_pos (add_pos (hk 1) (hk 2)) zero_lt_one
  have z1 : m*E ≤ (k 1+k 2+1)*a 1 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left za c.le)
    linarith only [dz,mul_le_mul_of_nonneg_right sm (nz 1),mul_nonneg (hk 0).le (nz 0),
      mul_nonneg (hk 3).le (nz 2),mul_nonneg (hk 7).le (nz 5)]
  have ka : k 8*a 0 < q := by
    linarith only [hm,h,mul_le_mul_of_nonneg_left (show a 0 ≤ x 0 from mn hx) (hk 8).le]
  have bnd := product hk hm.le bound hs ha (fun _ h => mn h) (ka.le.trans one)
  have a0 : k 1*a 1 ≤ (k 0+1)*a 0+loss k*P := by
    linarith only [da,bnd,mul_le_mul_of_nonneg_right sm (na 0),mul_nonneg (hk 9).le (na 7),
      mul_nonneg (hk 10).le (na 7)]
  linarith only [cap,mul_le_mul_of_nonneg_left z1 (mul_pos (hk 8) (hk 1)).le,
    mul_le_mul_of_nonneg_left a0 (mul_pos (hk 8) c).le,
    mul_lt_mul_of_pos_left ka (mul_pos c (add_pos (hk 0) zero_lt_one))]

#print axioms product
#print axioms supply
end JointStock
end
end GlobalEnvZ.Crossing.Net
