import ResidenceExchangeWidth
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def stockTest (k : Fin 11 → ℝ) (x : State) (g : ℝ) : Prop :=
  part x*Sensor.ratio k ≤ g ∧ part x ≤ g*(k 9+k 10)*delay k

theorem stock_budget (hk : ∀ i, 0 < k i)
    (hx : Growth.PositiveSteady k m E R x)
    (l : Potential (freeze k x hk hx.1) (k 10))
    {g : ℝ} (test : stockTest k x g) :
    part x*(l.a+l.extra)+g*(1+l.p-l.rate/k 7) ≤ g := by
  let q := freeze k x hk hx.1
  have pc : 0 ≤ part x := le_min (by norm_num)
    (div_pos (add_pos (hx.1 0) (hx.1 7)) (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))).le
  have e : l.extra ≤ l.rate/q.K := by
    apply max_le (div_nonneg l.nonneg q.hK.le)
    rw [sub_le_iff_le_add,← div_self q.hK.ne',← add_div]
    exact div_le_div_of_nonneg_right (by change k 10+_ ≤ _+(k 9+k 10); linarith [hk 9]) q.hK.le
  have cp : 0 < competition q := div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF))
  have a : part x ≤ g*(1/competition q) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ cp]; exact test.1
  have b : part x*(l.rate/q.K) ≤ g*l.rate*cycle q := by
    rw [← mul_div_assoc,div_le_iff₀ q.hK]
    have h : part x ≤ g*q.K*cycle q := test.2
    linarith only [mul_le_mul_of_nonneg_right h l.nonneg]
  obtain ⟨eq,t,_⟩ := accounting l
  change part x*(l.a+l.extra)+g*(1+l.p-l.rate/q.J) ≤ g
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right a (l.bounds (hk 10).le).1,
    b,mul_le_mul_of_nonneg_left e pc,congrArg (fun v => g*v) t]

#print axioms stock_budget
end
end GlobalEnvZ.Residence
