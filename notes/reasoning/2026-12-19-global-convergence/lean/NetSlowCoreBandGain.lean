import NetSlowCoreBandFeed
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

def bandCoeff (k : Nine.Rates) (l B e : ℝ) :=
  3*(k 1*k 4)+4*(k 1*k 3)+weight3 k*((2+B/k 10)/l)+e

theorem band_gain (hk : ∀ i, 0 < k i) (pl : 0 < l) (pe : 0 < e)
    (band : Band k m l B v u) :
    (workFactor k v (u-v)-k 8*e*(u-v) 7)^2 ≤
      (k 8*bandCoeff k l B e)^2*deviation (u-v) := by
  let z := u-v
  let M := Real.sqrt (deviation z)
  have pm : 0 ≤ M := Real.sqrt_nonneg _
  have mx : deviation z = M^2 := (Real.sq_sqrt (by unfold deviation; positivity)).symm
  obtain ⟨a,b,c,d,_⟩ := dev_bounds z mx pm
  have r : |z 0+z 7+z 1| ≤ 3*M := by
    linarith only [abs_add_le (z 0) (z 7),abs_add_le (z 0+z 7) (z 1),a,b,d]
  have s : |mobile z| ≤ 4*M := by
    unfold mobile
    linarith only [abs_add_le (z 0) (z 1),abs_add_le (z 0+z 1) (z 2),
      abs_add_le (z 0+z 1+z 2) (z 7),a,b,c,d]
  have h8 := hk 8
  have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  have p := mul_pos (hk 1) (hk 4)
  have q := mul_pos (hk 1) (hk 3)
  have rr : |response k z| ≤ k 1*k 4*(3*M)+k 1*k 3*(4*M) := by
    unfold response
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (k 1*k 3),abs_of_pos p,abs_of_pos q]
    exact add_le_add (mul_le_mul_of_nonneg_left r p.le) (mul_le_mul_of_nonneg_left s q.le)
  have f := band_feed hk pl band mx pm
  have bound : |workFactor k v z-k 8*e*z 7| ≤ k 8*bandCoeff k l B e*M := by
    unfold workFactor bandCoeff
    apply (abs_sub _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
    rw [abs_mul,abs_mul (weight3 k),abs_mul (k 8*e),abs_of_pos h8,abs_of_pos pw,
      abs_of_pos (mul_pos h8 pe)]
    convert add_le_add (add_le_add (mul_le_mul_of_nonneg_left rr h8.le)
      (mul_le_mul_of_nonneg_left f pw.le)) (mul_le_mul_of_nonneg_left d (mul_pos h8 pe).le) using 1
    ring
  have h := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs,mul_pow _ M,← mx] at h
  exact h

#print axioms band_gain

end
end GlobalEnvZ.Crossing.Net.SlowCore
