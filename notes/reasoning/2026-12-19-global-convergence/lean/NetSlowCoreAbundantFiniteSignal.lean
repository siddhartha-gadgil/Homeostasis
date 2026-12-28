import NetSlowCoreAbundantFiniteStorage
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

def slope (η a h y d : ℝ) := -d-(a*y-h)/η

theorem storage_signal {a h y d : ℝ → ℝ} {η c d₁ : ℝ}
    (pa : 0 < a t) (pe : 0 < η)
    (sum : HasDerivAt (fun s => a s+h s) (-d t) t)
    (dh : HasDerivAt h ((a t*y t-h t)/η) t)
    (dy : HasDerivAt y c t) (dd : HasDerivAt d d₁ t) :
    let r := fun s => slope η (a s) (h s) (y s) (d s)
    HasDerivAt (fun s => storage η (a s) (h s) (y s) (r s))
      ((a t+η*r t)*c + loss η (a t) (h t) (y t) (r t) + supply η (a t) (r t) (d t) d₁) t := by
  intro r
  have da : HasDerivAt a (r t) t := by
    convert sum.sub dh using 1
    · funext s; simp
    rfl
  apply storage_derivative pa da dh dy _ _ _ pe
  · exact dd.neg.sub (((da.mul dy).sub dh).div_const η)
  · rw [mul_div_cancel₀ _ pe.ne']
    ring
  simp [r,slope]

theorem loss_nonneg {η : ℝ} (pe : 0 ≤ η) (pa : 0 ≤ a) (ph : 0 ≤ h) (py : 0 ≤ y) :
    0 ≤ loss η a h y r := by unfold loss; positivity

#print axioms storage_signal
#print axioms loss_nonneg
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
