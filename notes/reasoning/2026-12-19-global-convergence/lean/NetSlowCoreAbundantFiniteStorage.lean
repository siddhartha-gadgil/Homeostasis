import NetSlowCoreAbundantFiniteFloor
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

def storage (η a h y r : ℝ) :=
  a*y-(a+h)*Real.log a+a-η^2/2*(r^2/a)

def loss (η a h y r : ℝ) := η/2*(h+a*y)*(r/a)^2

def supply (η a r d d₁ : ℝ) :=
  d*Real.log a+η^2*(d₁-d*r/(2*a))*(r/a)

set_option maxHeartbeats 1500000 in
theorem storage_derivative {a h y r : ℝ → ℝ} {η b c d d₁ : ℝ}
    (pa : 0 < a t)
    (da : HasDerivAt a (r t) t) (dh : HasDerivAt h b t) (dy : HasDerivAt y c t)
    (dr : HasDerivAt r (-d₁-(r t*y t+a t*c-b)/η) t)
    (bind : a t*y t = h t+η*b) (balance : r t+b = -d) (pe : 0 < η) :
    HasDerivAt (fun s => storage η (a s) (h s) (y s) (r s))
      ((a t+η*r t)*c + loss η (a t) (h t) (y t) (r t) + supply η (a t) (r t) d d₁) t := by
  have g := (((da.mul dy).sub ((da.add dh).mul (da.log pa.ne'))).add da).sub
    ((((dr.pow 2).div da pa.ne')).const_mul (η^2/2))
  convert g using 1
  all_goals try rfl
  unfold loss supply
  simp only [Pi.add_apply,Pi.pow_apply]
  rw [show d = -(r t+b) by linarith only [balance],show h t = a t*y t-η*b by linarith only [bind] ]
  field_simp
  ring

#print axioms storage_derivative
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
