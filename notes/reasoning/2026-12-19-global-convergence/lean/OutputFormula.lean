import OutputMono

namespace GlobalEnvZ.Output
noncomputable section

/-- The smaller root of the sensor budget quadratic. -/
def smallRoot (W Z P L : ℝ) :=
  let D := W*L+Z+P
  (D-Real.sqrt (D^2-4*W*Z*L))/(2*W)

theorem smallRoot_eq {W Z P L c : ℝ} (hw : 0 < W) (hp : 0 < P)
    (hc : 0 < c) (hl : c < L) (h : W*c+P*c/(L-c) = Z) :
    smallRoot W Z P L = c := by
  have hz : W*c < Z := by
    rw [← h]
    exact lt_add_of_pos_right _ (div_pos (mul_pos hp hc) (sub_pos.mpr hl))
  have eq := (div_eq_iff (sub_pos.mpr hl).ne').mp
    (show P*c/(L-c) = Z-W*c by linarith)
  have d : 0 < W*L+Z+P-2*W*c := by
    linarith only [hz,mul_lt_mul_of_pos_left hl hw,hp]
  have sq : (W*L+Z+P)^2-4*W*Z*L = (W*L+Z+P-2*W*c)^2 := by
    linarith only [congrArg (fun x => 4*W*x) eq]
  unfold smallRoot
  dsimp
  rw [sq,Real.sqrt_sq d.le,div_eq_iff (by positivity)]
  ring

open Nine Regulator
variable {k : Nine.Rates} {m E R u c : ℝ}

def complexAt (k : Nine.Rates) (m E R u : ℝ) :=
  let H := k 0/(k 0+m)*(k 7/k 10)
  smallRoot (1+timeCost k m*(k 7+m)+H) (E+H*floorC k m u)
    ((1+timeCost k m*m)*((k 6+k 7+m)/k 5)) (R-u)

theorem complexAt_eq (hp : ∀ i, 0 < k i) (hm : 0 < m) (hc : 0 < c)
    (hl : c < R-u) (he : cost k m R u c = E) :
    complexAt k m E R u = c := by
  have := time_pos hp hm
  have := hp 0
  have := hp 5
  have := hp 6
  have := hp 7
  have := hp 10
  unfold complexAt
  apply smallRoot_eq (by positivity) (by positivity) hc hl
  unfold cost load at he
  rw [mul_assoc (1+timeCost k m*m),mul_div_assoc]
  linarith only [he]

theorem complexAt_continuous (hp : ∀ i, 0 < k i) (hm : 0 < m) (E R : ℝ) :
    Continuous (complexAt k m E R) := by
  have := time_pos hp hm
  have := hp 0
  have := hp 7
  have := hp 10
  unfold complexAt smallRoot floorC
  fun_prop (disch := positivity)


def boundAt (k : Nine.Rates) (m E R u : ℝ) :=
  (k 7*complexAt k m E R u-m*u)/k 10

def adpAt (k : Nine.Rates) (m E R u : ℝ) :=
  let c := complexAt k m E R u
  let p := (k 6+k 7+m)*c/(k 5*(R-u-c))
  let t := ((k 7+m)*c+m*p)/k 4
  let z := (k 3+k 4+m)*t/k 2
  (k 1*z-m*boundAt k m E R u)/(k 0+m)

def bindingAt (k : Nine.Rates) (m E R u : ℝ) :=
  (k 9+k 10+m)*boundAt k m E R u/(adpAt k m E R u*(u-boundAt k m E R u))

theorem binding_continuous (hp : ∀ i, 0 < k i) (hm : 0 < m)
    (hc : complexAt k m E R u < R-u) (ha : 0 < adpAt k m E R u)
    (hy : boundAt k m E R u < u) : ContinuousAt (bindingAt k m E R) u := by
  have := hp 0
  have := hp 2
  have := hp 4
  have := hp 5
  have := hp 10
  have ec := complexAt_continuous hp hm E R
  have eb : Continuous (boundAt k m E R) := by unfold boundAt; fun_prop
  have ep := sub_pos.mpr hc
  have ea : ContinuousAt (adpAt k m E R) u := by
    unfold adpAt
    fun_prop (disch := positivity)
  exact ContinuousAt.div (continuousAt_const.mul eb.continuousAt)
    (ea.mul (continuousAt_id.sub eb.continuousAt)) (mul_pos ha (sub_pos.mpr hy)).ne'

theorem Realizes.inverse {l : ℝ} {x : Species} (h : Realizes k m E R u l x)
    (hp : ∀ i, 0 < k i) (hm : 0 < m) :
    bindingAt k m E R u = l ∧ ContinuousAt (bindingAt k m E R) u := by
  obtain ⟨_,hc,he⟩ := h.cost_eq hp hm
  obtain ⟨a,b⟩ := h.balances
  have px := h.2.1.1
  have ec := complexAt_eq hp hm (px 5) hc he
  have eb : boundAt k m E R u = x 7 := by
    unfold boundAt
    rw [ec,← a.bound,mul_div_cancel_left₀ _ (hp 10).ne']
  have ea : adpAt k m E R u = x 0 := by
    unfold adpAt
    dsimp only
    rw [ec,eb,← a.free,← a.transfer,mul_right_comm (k 5) (x 3),
      div_eq_iff (add_pos (hp 0) hm).ne']
    rw [mul_div_cancel_left₀ _ (mul_pos (hp 5) (px 4)).ne',← a.phosphate,
      mul_div_cancel_left₀ _ (hp 4).ne',← a.nucleotide,mul_div_cancel_left₀ _ (hp 2).ne',
      ← a.adp,mul_comm (x 0)]
  constructor
  · unfold bindingAt
    rw [eb,ea,← a.output,← b,mul_assoc,mul_div_cancel_right₀ _ (mul_pos (px 0) (px 6)).ne']
  · apply binding_continuous hp hm (by rw [ec]; exact hc) (by rw [ea]; exact px 0)
    rw [eb]
    linarith only [a.output,px 6]

theorem endpoint (hp : ∀ i, 0 < k i) (hm : 0 < m) (hu : 0 < u)
    (hc : floorC k m u < R-u) (he : cost k m R u (floorC k m u) = E) :
    bindingAt k m E R u = 0 ∧ ContinuousAt (bindingAt k m E R) u := by
  have := hp 0
  have := hp 1
  have := hp 2
  have := hp 3
  have := hp 4
  have := hp 5
  have := hp 6
  have := hp 7
  have cp : 0 < floorC k m u := div_pos (mul_pos hm hu) (hp 7)
  have ec := complexAt_eq hp hm cp hc he
  have eb : boundAt k m E R u = 0 := by
    unfold boundAt
    rw [ec,floorC,mul_div_cancel₀ _ (hp 7).ne',sub_self,zero_div]
  refine ⟨by unfold bindingAt; rw [eb,mul_zero,zero_div],?_⟩
  apply binding_continuous hp hm (by rw [ec]; exact hc) _ (eb.trans_lt hu)
  have := sub_pos.mpr hc
  unfold adpAt
  dsimp only
  rw [ec,eb,mul_zero,sub_zero]
  positivity

#print axioms Realizes.inverse
#print axioms endpoint
end
end GlobalEnvZ.Output
