import NetSlowCoreAxisPairTest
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


open Critical.Copy
variable {ν δ : ℝ}

def pairRadius (M p x : ℝ) := Real.sqrt (M+(x/p)^2)

def radiusRate (M p x y : ℝ) := (x/p)*(y/p)/pairRadius M p x

theorem pair_radius_pos (pm : 0 < M) (p x : ℝ) : 0 < pairRadius M p x :=
  Real.sqrt_pos.mpr (by positivity)

theorem radius_sq (pm : 0 < M) (p x : ℝ) : pairRadius M p x ^ 2 = M+(x/p)^2 :=
  Real.sq_sqrt (by positivity)

theorem radius_scalar (pm : 0 < M) (pp : 0 < p) (x : ℝ) : |x| ≤ p*pairRadius M p x := by
  rw [mul_comm,← div_le_iff₀ pp,← abs_of_pos pp,← abs_div,abs_of_pos pp]
  apply le_of_sq_le_sq _ (pair_radius_pos pm p x).le
  rw [sq_abs,radius_sq pm]
  linarith only [pm]

theorem radius_deriv {f : ℝ → ℝ} (pm : 0 < M) (p : ℝ) (h : HasDerivAt f y t) :
    HasDerivAt (fun s => pairRadius M p (f s)) (radiusRate M p (f t) y) t := by
  have e := ((((h.div_const p).pow 2).const_add M).sqrt
    (by simp only [Pi.pow_apply]; positivity))
  convert e using 1
  · rfl
  simp only [Pi.pow_apply,radiusRate,pairRadius]
  ring

theorem radius_speed (pm : 0 < M) (pp : 0 < p) (x : ℝ)
    (b : |y| ≤ p*d/2*pairRadius M p x) :
    |radiusRate M p x y| ≤ d/2*pairRadius M p x := by
  have r := pair_radius_pos pm p x
  have h : |x/p| ≤ pairRadius M p x := by
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp,mul_comm]
    exact radius_scalar pm pp x
  have j : |y/p| ≤ d/2*pairRadius M p x := by
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp]
    linarith only [b]
  unfold radiusRate
  rw [abs_div,abs_of_pos r,div_le_iff₀ r,abs_mul,mul_comm (d/2*_)]
  exact mul_le_mul h j (abs_nonneg _) r.le

#print axioms pair_radius_pos
#print axioms radius_sq
#print axioms radius_scalar
#print axioms radius_deriv
#print axioms radius_speed
end
end GlobalEnvZ.Crossing.Net.SlowCore
