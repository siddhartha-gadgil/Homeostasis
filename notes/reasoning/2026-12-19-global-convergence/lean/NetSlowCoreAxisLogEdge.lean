import NetSlowCoreAxisLogCompare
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



def logDrop (a x y : ℝ) := a*(y-x)/x+a*(x-y)/y

theorem log_drop {x : ℝ} (px : 0 < x) (py : 0 < y) (pc : 0 < c) (ac : c ≤ a) :
    0 ≤ logDrop a x y ∧ c*(y/x)-2*c ≤ logDrop a x y ∧ c*(x/y)-2*c ≤ logDrop a x y := by
  have id (b : ℝ) : logDrop b x y = b*(x-y)^2/(x*y) := by
    unfold logDrop
    field_simp
    ring
  have l : logDrop c x y ≤ logDrop a x y := by
    rw [id,id]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ac (sq_nonneg _)) (by positivity)
  have p : 0 ≤ logDrop c x y := by rw [id]; positivity
  have e : logDrop c x y = c*(y/x)+c*(x/y)-2*c := by
    unfold logDrop
    field_simp
    ring
  exact ⟨p.trans l,by linarith only [e,l,mul_pos pc (div_pos px py)],
    by linarith only [e,l,mul_pos pc (div_pos py px)]⟩

structure LogChain (c L : ℝ) (p f g : Fin 4 → ℝ) : Prop where
  lower : ∃ a b d : ℝ, c ≤ a ∧ c ≤ b ∧ c ≤ d ∧
    a*(f 1-f 0)-L*f 0 ≤ p 0*g 0 ∧
    a*(f 0-f 1)+b*(f 2-f 1)-L*f 1 ≤ p 1*g 1 ∧
    b*(f 1-f 2)+d*(f 3-f 2)-L*f 2 ≤ p 2*g 2 ∧
    d*(f 2-f 3)-L*f 3 ≤ p 3*g 3

#print axioms log_drop

end
end GlobalEnvZ.Crossing.Net.SlowCore
