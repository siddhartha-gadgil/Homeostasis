import AreaFlow
import AreaGenerated
import EqualRates

namespace GlobalEnvZ.Area
open Nine Flow Set Priced.Delivery
open Priced.Equal (rates)
noncomputable section

theorem body : Body Cert.data.ball := Cert.data.body Cert.positive Cert.spans

theorem elementary (j : ℕ) (hj : j < 8) : Controls Cert.data.ball (mode j) :=
  Cert.data.control j hj (Cert.complete j hj)

variable {b I J l m : ℝ}

theorem controls (hb : 0 ≤ b) (hi : 0 ≤ I) (hj : J ∈ Icc (0:ℝ) (1/20))
    (hl : 0 ≤ l) (x y : Species) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : l*x 6 ≤ 2) :
    Controls Cert.data.ball (secant (rates b I J l) x y) := by
  have h := base body elementary (L := l*x 6) ⟨mul_nonneg hl (hx 6),hu⟩ hj
  have h₀ := (elementary 0 (by norm_num)).scale
    (div_nonneg (mul_nonneg hl (hy 0)) (by norm_num : (0:ℝ) ≤ 2000))
  have h₁ := (elementary 1 (by norm_num)).scale
    (div_nonneg (mul_nonneg hb (hx 3)) (by norm_num : (0:ℝ) ≤ 2000))
  have h₂ := (elementary 2 (by norm_num)).scale
    (div_nonneg hi (by norm_num : (0:ℝ) ≤ 2000))
  have h₃ := (elementary 3 (by norm_num)).scale
    (div_nonneg (mul_nonneg hb (hy 4)) (by norm_num : (0:ℝ) ≤ 2000))
  convert ((((h.add h₀ body).add h₁ body).add h₂ body).add h₃ body) using 1
  funext z
  rw [secant,frozen_apply]
  ext i
  fin_cases i <;> simp [mode,rates,Nine.base,K,update,B,Z,H,Q,P,U,vec,-mul_eq_zero] <;> ring!

/-- The six-dimensional equation of variations in the fixed-total class. -/
def Variation (k : Nine.Rates) (m : ℝ) (z : ℝ → Species) (x : ℝ → X) (t : ℝ) :=
  HasDerivAt x (secant k (z t) (z t) (x t) - m • x t) t

theorem contraction (hb : 0 ≤ b) (hi : 0 ≤ I) (hj : J ∈ Icc (0:ℝ) (1/20))
    (hl : 0 ≤ l) {z : ℝ → Species} {x y : ℝ → X} {r s : ℝ}
    (hrs : r ≤ s) (hz : ∀ t ∈ Icc r s, 0 ≤ z t) (hu : ∀ t ∈ Icc r s, l*z t 6 ≤ 2)
    (hx : ∀ t ∈ Icc r s, Variation (rates b I J l) m z x t)
    (hy : ∀ t ∈ Icc r s, Variation (rates b I J l) m z y t) :
    Real.exp (2*m*s) * gauge Cert.data.ball (wedge (x s) (y s)) ≤
      Real.exp (2*m*r) * gauge Cert.data.ball (wedge (x r) (y r)) :=
  decay body (m := m) (F := fun t => secant (rates b I J l) (z t) (z t)) hrs
    (fun t ht => controls hb hi hj hl _ _ (hz t ht) (hz t ht) (hu t ht)) hx hy

#print axioms body
#print axioms contraction
end
end GlobalEnvZ.Area
