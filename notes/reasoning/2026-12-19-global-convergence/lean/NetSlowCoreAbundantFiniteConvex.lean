import NetSlowCoreAbundantFiniteEntropy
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

def cost (η a r : ℝ) := a*Real.log a-a+1+η^2/2*(r^2/a)

theorem gap (η a b r s : ℝ) (pa : 0 < a) (pb : 0 < b) :
    supply η a r (a-b) (r-s) - (cost η a r-cost η b s) =
      b*(a/b-1-Real.log (a/b)) + η^2/2*b*(r/a-s/b)^2 := by
  unfold supply cost
  rw [Real.log_div pa.ne' pb.ne']
  field_simp
  ring

theorem tangent (η r s : ℝ) (pa : 0 < a) (pb : 0 < b) :
    cost η a r-cost η b s ≤ supply η a r (a-b) (r-s) := by
  rw [← sub_nonneg,gap _ _ _ _ _ pa pb]
  have l := sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos pa pb))
  positivity

theorem cost_deriv {a r : ℝ → ℝ} (η : ℝ)
    (da : HasDerivAt a b t) (dr : HasDerivAt r c t) (pa : 0 < a t) :
    HasDerivAt (fun s => cost η (a s) (r s)) (supply η (a t) (r t) b c) t := by
  have g := (((da.mul (da.log pa.ne')).sub da).add_const 1).add
    (((dr.pow 2).div da pa.ne').const_mul (η^2/2))
  convert g using 1
  all_goals try rfl
  simp only [supply,Pi.pow_apply]
  field_simp
  ring

#print axioms tangent
#print axioms cost_deriv
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
