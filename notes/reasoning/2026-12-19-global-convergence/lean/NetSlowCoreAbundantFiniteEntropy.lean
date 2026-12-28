import NetSlowCoreAbundantFiniteSignal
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

theorem entropy (pw : 1 ≤ P) (t : ℝ) :
    let η := (N+q 10+q 9)⁻¹
    let a := fun s => x s 0
    let h := fun s => x s 7
    let y := fun s => η*x s 6
    let d := fun s => -poolDrive q (x s) 0 0
    let r := fun s => slope η (a s) (h s) (y s) (d s)
    HasDerivAt y (deriv y t) t ∧ HasDerivAt d (deriv d t) t ∧
      HasDerivAt a (r t) t ∧ 0 ≤ loss η (a t) (h t) (y t) (r t) ∧
      HasDerivAt (fun s => storage η (a s) (h s) (y s) (r s))
        ((a t+η*r t)*deriv y t + loss η (a t) (h t) (y t) (r t) +
          supply η (a t) (r t) (d t) (deriv d t)) t := by
  intro η a h y d r
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw ha.rates
  have pk := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos ha.hn po) (ha.rates.1 9).1
  have pe : 0 < η := inv_pos.mpr pk
  have pa : 0 < a t := ha.adp_positive pw t
  have sum : HasDerivAt (fun s => a s+h s) (-d t) t := by
    rw [show -d t = poolDrive q (x t) 0 0 by simp [d] ]
    exact ha.rows t 0
  have dh : HasDerivAt h ((a t*y t-h t)/η) t := by
    convert ha.binding t using 1
    unfold a y h η
    field_simp
  have da : HasDerivAt a (r t) t := by
    convert sum.sub dh using 1
    · funext s; simp
    rfl
  obtain ⟨_,_,_,df⟩ := ha.free_balance t
  obtain ⟨_,_,_,dj⟩ := ha.transfer t
  have dd : DifferentiableAt ℝ d t := by
    simp only [d,poolDrive,Matrix.cons_val_zero]
    exact (((df.const_mul (q 1)).sub (da.const_mul (q 0))).sub (sum.const_mul (q 9))).neg.differentiableAt
  have dy : DifferentiableAt ℝ y t := by
    have g := (((ha.rows t 2).sub dj).sub dh).const_mul η
    convert g.differentiableAt using 1
    funext s
    simp [y,poolRead,Cut.total,h]
  exact ⟨dy.hasDerivAt,dd.hasDerivAt,da,
    loss_nonneg pe.le pa.le (ha.nonneg t 7 (by decide))
      (mul_nonneg pe.le (ha.nonneg t 6 (by decide))),
    storage_signal pa pe sum dh dy.hasDerivAt dd.hasDerivAt⟩

end Absolute
#print axioms Absolute.entropy
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
