import NetSlowCoreAbundantReductionZero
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


namespace Instant
variable {q : Fin 11 → ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 2300000 in
theorem vanishing (pw : 1 ≤ P) (h : LimitSystem P L q x) (e : q 5 = 0) (t : ℝ) :
    x t 0 = 0 ∧ x t 1 = 0 ∧ x t 2 = 0 := by
  obtain ⟨pa,pb,pc,pd,pf,po'⟩ := box_positive pw h.rates
  obtain ⟨φ,hφ,eq⟩ := h.graph
  let Z := fun u : Species => q 1/q 0*u 1
  let T := fun u : Species => (q 1/q 0*(q 3+q 4)/q 2)*u 2
  have good : Good (q 0) (q 1) (q 10) ((q 3+q 4)/q 1) (q 4/q 1)
      (q 2/(q 3+q 4)) (q 10/q 1) (q 9) :=
    ⟨pa,pb,po',by positivity,by positivity,by positivity,by positivity,(h.rates.1 9).1,
      div_le_div_of_nonneg_right (le_add_of_nonneg_left pd.le) pb.le⟩
  suffices φ (splitCoord (x t)) = 0 ∧ Z (x t) = 0 ∧ T (x t) = 0 by
    exact ⟨(eq t).trans this.1,
      (mul_eq_zero.mp this.2.1).resolve_left (by positivity),
      (mul_eq_zero.mp this.2.2).resolve_left (by positivity)⟩
  apply collapse good hφ h.box Z T (by unfold Z; fun_prop) (by unfold T; fun_prop) _ _ _ t
  · intro s
    rw [← eq s]
    unfold Z T
    convert (reduced h e s).1.const_mul (q 1/q 0) using 1
    field_simp
    ring
  · intro s
    unfold Z T
    convert (reduced h e s).2.1.const_mul (q 1/q 0*(q 3+q 4)/q 2) using 1
    field_simp
    ring
  intro s
  rw [← eq s]
  unfold Z T
  convert (reduced h e s).2.2 using 1
  field_simp
  ring

#print axioms vanishing
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
