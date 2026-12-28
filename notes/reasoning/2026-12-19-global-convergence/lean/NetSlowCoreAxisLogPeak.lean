import NetSlowCoreAxisLogTransfer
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



theorem transfer_stationary {D q v : ℝ → ℝ} {J dq dv dD : ℝ}
    (pl : 0 < L) (dd : HasDerivAt D dD 0) (qd : HasDerivAt q dq 0) (vd : HasDerivAt v dv 0)
    (mx : ∀ t, D t+2/J*q t-L*min (q t) (v t) ≤ D 0+2/J*q 0-L*min (q 0) (v 0)) :
    (q 0 ≤ v 0 ∧ dD+2/J*dq-L*dq = 0) ∨
    (v 0 ≤ q 0 ∧ dD+2/J*dq-L*dv = 0) := by
  have b := dd.add (qd.const_mul (2/J))
  rcases le_total (q 0) (v 0) with h|h
  · left
    refine ⟨h,?_⟩
    have loc : IsLocalMax (fun t => D t+2/J*q t-L*q t) 0 := by
      apply Eventually.of_forall
      intro t
      have r := mx t
      rw [min_eq_left h] at r
      exact le_trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (min_le_left (q t) (v t)) pl.le) _) r
    exact loc.hasDerivAt_eq_zero (b.sub (qd.const_mul L))
  right
  refine ⟨h,?_⟩
  have loc : IsLocalMax (fun t => D t+2/J*q t-L*v t) 0 := by
    apply Eventually.of_forall
    intro t
    have r := mx t
    rw [min_eq_right h] at r
    exact le_trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (min_le_right (q t) (v t)) pl.le) _) r
  exact loc.hasDerivAt_eq_zero (b.sub (vd.const_mul L))

#print axioms transfer_stationary
end
end GlobalEnvZ.Crossing.Net.SlowCore
