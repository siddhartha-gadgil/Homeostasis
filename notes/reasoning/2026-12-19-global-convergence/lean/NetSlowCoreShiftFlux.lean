import NetSlowCoreShiftSquare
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

variable {e h Y P U s : ℝ}



open Real
variable {X K O j : ℝ}

set_option maxHeartbeats 2200000 in
theorem shift_flux (py : 0 < y) (ps : 0 < s) (yb : y ≤ B) (sb : s ≤ B)
    (pl : 0 < l) (lp : l ≤ p) (la : 3*l ≤ a) (nx : 0 ≤ a+X)
    (hm : 0 ≤ m) (po : 0 < O) (pk : 0 < K) (pn : 0 ≤ N)
    (eq : b*O = K*a) :
    marginal p b y s*(j-O*(s-y)-m*(s-p))-
      (s-y)/y*(j+N*(s-y)-K*a*(y-p)-K*X*(y-l)-m*(y-p)) ≤
      (marginal p b y s-(s-y)/y)*j+K*X*(s-y)+K*X^2/2-(N+O)/B*(s-y)^2 := by
  have pa : 0 < a := by linarith only [pl,la]
  have pb := nonneg_of_mul_nonneg_left ((mul_pos pk pa).le.trans eq.ge) po
  have g := mul_nonneg hm (entropy_damping py ps (pl.le.trans lp) pb)
  have e : (s-y)/y*(K*a*(y-p))-b*((s-p)/s)*(O*(s-y)) =
      -(K*(a*p*(s-y)^2/(y*s))) := by
    field_simp
    linear_combination -y*(s-p)*(s-y)*eq
  have f : (s-y)/y*(K*X*(y-l)) = K*X*(s-y)-K*(l*X*(s-y)/y) := by
    field_simp
  have r : (s-y)/y*(N*(s-y)) = N*((s-y)^2/y) := by ring
  have z := mul_le_mul_of_nonneg_left (shift_square py ps pl lp la nx) pk.le
  have u := mul_le_mul_of_nonneg_left (shift_log py ps yb sb) po.le
  have v := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg (s-y)) py yb) pn
  unfold marginal at g ⊢
  linear_combination g + e + f - r + z + u + v

#print axioms shift_flux

end
end GlobalEnvZ.Crossing.Net.SlowCore
