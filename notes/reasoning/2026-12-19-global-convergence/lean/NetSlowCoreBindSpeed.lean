import NetSlowCoreBinding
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

theorem weak_drift (hl : 0 < l) (hm : 0 ≤ m) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (lim : p+r ≤ B) (eq : t+(l+m+p+r)*c = -r*z-p*y) :
    c^2+(2*c/l)*t ≤ (B/l)^2*(z^2+y^2) := by
  have e : (r*z+p*y)^2 ≤ B^2*(z^2+y^2) := by
    have h : r^2+p^2 ≤ B^2 := by
      linarith only [mul_nonneg hp hr,pow_le_pow_left₀ (add_nonneg hp hr) lim 2]
    linarith only [mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg z) (sq_nonneg y)),
      sq_nonneg (p*z-r*y)]
  rw [div_mul_eq_mul_div,div_pow,div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : l^2 ≠ 0),
    show 2*c*t/l*l^2 = 2*c*t*l by field_simp]
  linarith only [e,sq_nonneg (l*c+r*z+p*y),congrArg (fun x => 2*l*c*x) eq,
    mul_nonneg (mul_nonneg hl.le (add_nonneg (add_nonneg hm hp) hr)) (sq_nonneg c)]

theorem bind_gain {J : ℝ} (hl : 0 < l) (hm : 0 ≤ m) (hb : 0 < b)
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ c z y t : ℝ, 0 ≤ p-c-z → 0 ≤ r-c-y →
      b*(p+(r-c-y)) ≤ B → t = b*((p-c-z)*(r-c-y)-p*r)-(l+m)*c →
      (J*c)^2+f c*t ≤ 53*(min J (B*J/l))^2*(z^2+y^2) := by
  rcases le_total J (B*J/l) with h|h
  · rw [min_eq_left h]
    have pd (c : ℝ) : 0 < resistance (l+m) b p r c := by unfold resistance; positivity
    refine ⟨fun c => J^2*(6*c/resistance (l+m) b p r c),?_,?_⟩
    · have ct : Continuous (resistance (l+m) b p r) := by unfold resistance; fun_prop
      exact continuous_const.mul ((continuous_const.mul continuous_id).div ct (fun c => (pd c).ne'))
    intro c z y t pp rr _ eq
    linarith only [mul_le_mul_of_nonneg_left
      (binding_drift (add_pos_of_pos_of_nonneg hl hm) hb hp hr pp rr eq) (sq_nonneg J)]
  rw [min_eq_right h]
  refine ⟨fun c => J^2*(2*c/l),by fun_prop,?_⟩
  intro c z y t _ rr lim eq
  have d := weak_drift (c := c) (z := z) (y := y) (t := t) (B := B) hl hm
    (mul_nonneg hb.le hp) (mul_nonneg hb.le rr) (by linarith only [lim]) (by rw [eq]; ring)
  rw [show B*J/l = J*(B/l) by ring,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg J),
    mul_nonneg (mul_nonneg (sq_nonneg J) (sq_nonneg (B/l))) (add_nonneg (sq_nonneg z) (sq_nonneg y))]

#print axioms bind_gain
end
end GlobalEnvZ.Crossing.Net.SlowCore
