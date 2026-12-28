import NetSlowCoreSixGlobal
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


/- A common transfer cutoff with no upper bound on growth or exchange speeds.
The parameters g,b bound inverse growth and inverse ADP association
rate B respectively, while p,r,f bound A/B, C/D and F/m. -/
set_option maxHeartbeats 1800000 in
theorem six_uniform (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (pm : 0 < m) (gm : 1 ≤ g*m) (bb : 1 ≤ b*k 1)
    (pa : k 0 ≤ p*k 1) (rc : k 2 ≤ r*k 3) (ff : k 4 ≤ f*m)
    (slow : (2*g+(1+(f+1)*r)*(p*g+2*b))*speed k E R ≤ 1) :
    Cut.ClassGlobal k m E R := by
  have pb := pos_of_mul_pos_left (zero_lt_one.trans_le bb) (hk 1).le
  have pp := pos_of_mul_pos_left ((hk 0).trans_le pa) (hk 1).le
  have pr := pos_of_mul_pos_left ((hk 2).trans_le rc) (hk 3).le
  have pf := pos_of_mul_pos_left ((hk 4).trans_le ff) pm.le
  have d := add_pos (add_pos (hk 3) (hk 4)) pm
  have l : supplyCost k m ≤ m*(1+(f+1)*r) := by
    unfold supplyCost
    rw [mul_add m 1,mul_one]
    apply add_le_add le_rfl
    rw [div_le_iff₀ d]
    have a : k 4+m ≤ m*(f+1) := by linarith only [ff]
    have c : k 2 ≤ r*(k 3+k 4+m) :=
      rc.trans (mul_le_mul_of_nonneg_left (by linarith only [hk 4,pm]) pr.le)
    linarith only [mul_le_mul a c (hk 2).le (by positivity)]
  have u : k 0+2*m ≤ (p*g+2*b)*m*k 1 := by
    linarith only [pa,mul_le_mul_of_nonneg_left gm (mul_pos pp (hk 1)).le,
      mul_le_mul_of_nonneg_left bb pm.le]
  have cost : 2*m*k 1+supplyCost k m*(k 0+2*m) ≤
      (2*g+(1+(f+1)*r)*(p*g+2*b))*(m^2*k 1) := by
    linarith only [mul_le_mul l u (by have := hk 0; positivity) (by positivity),
      mul_le_mul_of_nonneg_left gm (mul_pos pm (hk 1)).le]
  apply six_global hk he hr pm
  linarith only [mul_le_mul_of_nonneg_right cost (speed_pos hk he hr).le,
    mul_le_mul_of_nonneg_right slow (mul_nonneg (sq_nonneg m) (hk 1).le)]

#print axioms six_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
