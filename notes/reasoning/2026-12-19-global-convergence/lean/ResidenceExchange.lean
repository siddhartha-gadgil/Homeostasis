import ResidenceExchangeCost
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def exchangeTest (k : Fin 11 → ℝ) (g : ℝ) : Prop :=
  Sensor.ratio k ≤ 2*g ∧
  1+k 1/(k 9+k 10) ≤ 2*g*(1/Sensor.ratio k+k 1*delay k)

theorem exchange_bound (q : Chain) {O g γ : ℝ} (l : Potential q O)
    (hk : O ≤ q.K) (hg : 0 ≤ g)
    (hc : 0 ≤ γ) (cap : γ ≤ 1/2)
    (link : γ*(l.a+l.rate/q.B) ≤ l.a)
    (ha : competition q ≤ 2*g)
    (h : 1+q.B/q.K ≤ 2*g*(1/competition q+q.B*cycle q)) :
    γ*(l.a+l.extra)+g*(1+l.p-l.rate/q.J) ≤ g := by
  have cp : 0 < competition q := div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF))
  have a : 1 ≤ 2*(g*(1/competition q)) := by
    rw [mul_one_div,← mul_div_assoc,le_div_iff₀ cp]
    linarith only [ha]
  have b : 1/competition q ≤ q.B*cycle q := by
    have c := q.hC
    have d := q.hD
    have f := q.hF
    have j := q.hJ
    have p := q.hB
    unfold competition cycle
    field_simp
    linarith only [mul_pos c j,mul_pos c f]
  have hr := div_nonneg l.nonneg q.hB.le
  have bd := exchange_cost hr hc cap link a (mul_le_mul_of_nonneg_left b hg)
    (d := q.B/q.K) (by linarith only [h])
  have e : l.extra ≤ q.B/q.K*(l.rate/q.B) := by
    rw [show q.B/q.K*(l.rate/q.B) = l.rate/q.K by
      have p := q.hB
      field_simp]
    apply max_le (div_nonneg l.nonneg q.hK.le)
    rw [sub_le_iff_le_add,← div_self q.hK.ne',← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hk]) q.hK.le
  have eq : g*(q.B*cycle q)*(l.rate/q.B) = g*l.rate*cycle q := by
    have p := q.hB
    field_simp
  obtain ⟨w,t,_⟩ := accounting l
  rw [w]
  linarith only [bd,eq,mul_le_mul_of_nonneg_left e hc,congrArg (fun v => g*v) t]

def part (x : State) := min (1/2 : ℝ) ((x 0+x 7)/(x 0+x 7+x 1))

theorem exchange_budget (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x)
    (l : Potential (freeze k x hk hx.1) (k 10))
    {g : ℝ} (hg : 0 ≤ g) (test : exchangeTest k g) :
    part x*(l.a+l.extra)+g*(1+l.p-l.rate/k 7) ≤ g := by
  have p := add_pos (hx.1 0) (hx.1 7)
  have d := add_pos p (hx.1 1)
  have hK := add_pos (hk 9) (hk 10)
  have f := hx.2 0
  have h := hx.2 7
  norm_num [envz_field] at f h
  have c : (k 9+k 10)*(x 0+x 7) ≤ (k 9+k 10+k 8*x 6)*x 0 := by
    linarith only [h,mul_nonneg hm (hx.1 7).le]
  have a : k 0*l.a = l.rate+k 8*x 6*((k 10+l.rate)/(k 9+k 10)) := l.adp
  have u : l.rate*(k 9+k 10+k 8*x 6) ≤ k 0*(k 9+k 10)*l.a := by
    field_simp at a
    linarith only [a,mul_pos (mul_pos (hk 8) (hx.1 6)) (hk 10)]
  have hl := (l.bounds (hk 10).le).1
  refine exchange_bound _ l (le_add_of_nonneg_left (hk 9).le) hg
    (le_min (by norm_num) (div_pos p d).le) (min_le_left _ _) ?_ test.1 test.2
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (add_nonneg hl (div_nonneg l.nonneg (hk 1).le)))
  exact exchange_link (hx.1 0) (hx.1 1) p hK hl l.nonneg
    (by linarith only [f,h,mul_nonneg hm p.le]) c u (hk 1)

#print axioms exchange_bound
#print axioms exchange_budget
end
end GlobalEnvZ.Residence
