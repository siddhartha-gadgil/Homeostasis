import NetSlowCoreAbundantFiniteAbsolute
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

open Delay
namespace Absolute
variable (ha : Absolute P L E N q x)
include ha

theorem transfer (t : ℝ) :
    ∃ j : ℝ, 0 ≤ j ∧ (j = 0 → donorPool (x t) = 0) ∧
      HasDerivAt (fun s => donorPool (x s))
        (q 4*x t 2-q 9*donorPool (x t)-j) t := by
  have n := fun i => (ha.rates.1 i).1
  rcases (n 5).eq_or_lt with e|pl
  · have z (s) : donorPool (x s) = 0 := by
      have a := ha.rows s 3
      simp [poolRead,poolDrive,← e] at a
      simpa using a.unique (hasDerivAt_const _ _)
    refine ⟨q 4*x t 2,mul_nonneg (n 4) (ha.nonneg t 2 (by decide)),fun _ => z t,?_⟩
    simp only [z,mul_zero,sub_zero,sub_self]
    exact hasDerivAt_const _ _
  have pos (s) : 0 ≤ Delay.flux q (x s) := by
    unfold Delay.flux
    split
    · exact div_nonneg (add_nonneg (ha.nonneg s 3 (by decide)) (ha.nonneg s 5 (by decide))) pl.le
    exact div_nonneg (mul_nonneg (n 7) (ha.nonneg s 5 (by decide))) (n 6)
  obtain ⟨d,b,g⟩ := filter_balances ha.rates ha.rows pl t
  refine ⟨Delay.flux q (x t),pos t,?_,d⟩
  intro z
  have loc : IsLocalMin (fun s => Delay.flux q (x s)) t :=
    Eventually.of_forall fun s => z.le.trans (pos s)
  simpa [z,loc.hasDerivAt_eq_zero b] using g

theorem free_balance (t : ℝ) :
    ∃ j : ℝ, 0 ≤ j ∧ (j = 0 → donorPool (x t) = 0) ∧
      HasDerivAt (fun s => x s 1)
        (q 0*x t 0-(q 1+q 2+q 9)*x t 1+q 3*x t 2+j+q 9*E) t := by
  obtain ⟨j,n,z,d⟩ := ha.transfer t
  refine ⟨j,n,z,?_⟩
  convert (((ha.rows t 0).add (ha.rows t 1)).add d).const_sub E using 1
  · funext s
    have a := ha.totals s
    simp [poolRead]
    unfold mass at a
    linarith only [a]
  have a := ha.totals t
  unfold mass at a
  simp [poolDrive]
  linarith only [congrArg (fun r => q 9*r) a]

end Absolute
#print axioms Absolute.free_balance
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
