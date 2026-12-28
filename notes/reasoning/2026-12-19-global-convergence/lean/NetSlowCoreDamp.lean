import NetSlowCoreAbsorb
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

variable {e h Y P U : ℝ}

theorem mix_loss (pl : 0 < l) (ny : 0 ≤ Y) (by' : Y ≤ B) (a U : ℝ) :
    -(B^2/l*a^2+l/4*U^2) ≤ Y*a*U := by
  apply le_of_mul_le_mul_left _ pl
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ny by' 2) (sq_nonneg a)
  have eq : l*(B^2/l) = B^2 := mul_div_cancel₀ _ pl.ne'
  linarith only [t,congrArg (fun x => x*a^2) eq,sq_nonneg (Y*a+l/2*U)]

theorem damping (pl : 0 < l) (pe : 0 < e) (low : l ≤ P)
    (ny : 0 ≤ Y) (by' : Y ≤ B) (nq : 0 ≤ Q) (bq : Q ≤ B)
    (bo : N ≤ B) (cost : e*(l/2+B+B^2/l) ≤ l)
    (a z t h U : ℝ) :
    e*l/2*(a^2+z^2+t^2+h^2+U^2) ≤
      l*(a^2+z^2+t^2+h^2)+e*(-N*h^2+P*U^2+Y*a*U-Q*U*h) := by
  have b := ny.trans by'
  have c : e*l/2 ≤ l := by
    linarith only [cost,show 0 ≤ e*B by positivity,show 0 ≤ e*(B^2/l) by positivity]
  have ca : e*l/2+e*(B^2/l) ≤ l := by linarith only [cost,show 0 ≤ e*B by positivity]
  linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg z),
    mul_le_mul_of_nonneg_right c (sq_nonneg t),mul_le_mul_of_nonneg_right ca (sq_nonneg a),
    mul_le_mul_of_nonneg_right cost (sq_nonneg h),
    mul_le_mul_of_nonneg_left (mix_loss pl ny by' a U) pe.le,
    mul_le_mul_of_nonneg_left (mix_loss pl nq bq (-h) U) pe.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low (sq_nonneg U)) pe.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bo (sq_nonneg h)) pe.le]

#print axioms damping

end
end GlobalEnvZ.Crossing.Net.SlowCore
