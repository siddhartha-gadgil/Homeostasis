import NetSlowCoreChain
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

open Real
variable {s j O : ℝ}

def entropy (p b y s : ℝ) :=
  s*(log s-log y)+y-s+b*(s-p-p*(log s-log p))

def marginal (p b y s : ℝ) := log s-log y+b*((s-p)/s)

theorem entropy_deriv {Y V : ℝ → ℝ} {dy ds : ℝ}
    (hy : HasDerivAt Y dy t) (hs : HasDerivAt V ds t)
    (py : 0 < Y t) (ps : 0 < V t) :
    HasDerivAt (fun r => entropy p b (Y r) (V r))
      (marginal p b (Y t) (V t)*ds-(V t-Y t)/Y t*dy) t := by
  have dy' := hy.log py.ne'
  have ds' := hs.log ps.ne'
  convert ((((hs.mul (ds'.sub dy')).add hy).sub hs).add
    (((hs.sub_const p).sub (((ds'.sub_const (log p)).const_mul p))).const_mul b)) using 1
  · rfl
  unfold marginal
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem log_gap (py : 0 < y) (ps : 0 < s) : s-y ≤ s*(log s-log y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos py ps)
  rw [Real.log_div py.ne' ps.ne'] at h
  have e := mul_le_mul_of_nonneg_right h ps.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ps.ne'] at e
  linarith

theorem entropy_damping (py : 0 < y) (ps : 0 < s) (pp : 0 ≤ p) (pb : 0 ≤ b) :
    0 ≤ marginal p b y s*(s-p)-(s-y)/y*(y-p) := by
  have g : 0 ≤ (s-y)/y-(log s-log y) := by
    have e := log_gap ps py
    apply sub_nonneg.mpr
    apply (le_div_iff₀ py).mpr
    linarith
  unfold marginal
  have e : b*((s-p)/s)*(s-p) = b*(s-p)^2/s := by ring
  linarith only [e,show 0 ≤ b*(s-p)^2/s by positivity,
    log_gap py ps,mul_nonneg pp g,div_mul_cancel₀ (s-y) py.ne']

#print axioms entropy_deriv
#print axioms entropy_damping

set_option maxHeartbeats 1000000 in
theorem entropy_flux (py : 0 < y) (ps : 0 < s) (pp : 0 ≤ p) (pb : 0 ≤ b)
    (hm : 0 ≤ m) (po : 0 ≤ O) :
    marginal p b y s*(j-O*(s-y)-m*(s-p))-
      (s-y)/y*(j+N*(s-y)-b*O*(y-p)-a*y-m*(y-p)) ≤
      (marginal p b y s-(s-y)/y)*j+a*(s-y)-N/y*(s-y)^2 := by
  have h : 0 ≤ (s-y)*(log s-log y) := by
    linarith only [log_gap py ps,log_gap ps py]
  have e : (s-y)/y*(b*O*(y-p))-b*((s-p)/s)*(O*(s-y)) =
      -(b*O*p*(s-y)^2/(y*s)) := by field_simp; ring
  have f : (s-y)/y*(a*y) = a*(s-y) := by field_simp
  have g := mul_nonneg hm (entropy_damping py ps pp pb)
  unfold marginal at g ⊢
  have r : (s-y)/y*(N*(s-y)) = N/y*(s-y)^2 := by ring
  linarith only [r,e,f,g,mul_nonneg po h,show 0 ≤ b*O*p*(s-y)^2/(y*s) by positivity]

#print axioms entropy_flux

end
end GlobalEnvZ.Crossing.Net.SlowCore
