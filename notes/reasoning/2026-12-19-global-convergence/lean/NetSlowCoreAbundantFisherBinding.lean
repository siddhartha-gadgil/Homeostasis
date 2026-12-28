import NetSlowCoreAbundantFisherCharges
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

def shiftStore (η σ a h y r : ℝ) :=
  a*y-(a+h)*Real.log a+a-η*σ/2*(r^2/a)

def shiftSupply (η σ a r d d₁ : ℝ) :=
  d*Real.log a+η*σ*(d₁-d*r/(2*a))*(r/a)-(η-σ)*(info a r+d*(r/a))

set_option maxHeartbeats 1500000 in
theorem shift_derivative {a h y r : ℝ → ℝ} {η σ b c d d₁ : ℝ}
    (pa : 0 < a t)
    (da : HasDerivAt a (r t) t) (dh : HasDerivAt h b t) (dy : HasDerivAt y c t)
    (dr : HasDerivAt r (-d₁-(r t*y t+a t*c-b)/η) t)
    (bind : a t*y t = h t+η*b) (balance : r t+b = -d) (pe : 0 < η) :
    HasDerivAt (fun s => shiftStore η σ (a s) (h s) (y s) (r s))
      ((a t+σ*r t)*c + loss σ (a t) (h t) (y t) (r t) + shiftSupply η σ (a t) (r t) d d₁) t := by
  have g := (((da.mul dy).sub ((da.add dh).mul (da.log pa.ne'))).add da).sub
    ((((dr.pow 2).div da pa.ne')).const_mul (η*σ/2))
  convert g using 1
  all_goals try rfl
  unfold loss shiftSupply info
  simp only [Pi.add_apply,Pi.pow_apply]
  rw [show d = -(r t+b) by linarith only [balance],show h t = a t*y t-η*b by linarith only [bind] ]
  field_simp
  ring


theorem domination {η σ X Z : ℝ} (pa : 0 < a) (pz : 0 < z) (pe : 0 < η) (ps : 0 < σ)
    (p : 0 < A) :
    A*((a-z)*Real.log a)+A*η*σ/2*(info a X-info z Z)-
      (η-σ)*(info a X+A*((a-z)*(X/a))) ≤
    shiftSupply η σ a X (A*(a-z)) (A*(X-Z)) := by
  have m := info_tangent pa pz X Z
  unfold shiftSupply
  rw [show A*(a-z)*X/(2*a) = A*(a-z)*(X/a)/2 by ring]
  linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ A*η*σ/2 by positivity)]

end Fisher
#print axioms Fisher.shift_derivative
#print axioms Fisher.domination
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
