import NetSlowCoreAbundantFiniteFlux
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

theorem adp_positive (pw : 1 ≤ P) (t : ℝ) : 0 < x t 0 := by
  obtain ⟨_,pb,_,pd,_,po⟩ := box_positive pw ha.rates
  have m := (ha.rates.1 9).1
  have n := ha.nonneg t
  by_contra! h
  have az := le_antisymm h (n 0 (by decide))
  have amin : IsLocalMin (fun s => x s 0) t :=
    Eventually.of_forall fun s => az.le.trans (ha.nonneg s 0 (by decide))
  have d := (ha.rows t 0).sub (ha.binding t)
  simp [poolRead,poolDrive,az] at d
  rw [show ((fun s => x s 0 + x s 7) - fun r => x r 7) = (fun s => x s 0) by
    funext s; simp] at d
  have eq := amin.hasDerivAt_eq_zero d
  have z : x t 1 = 0 := by
    have b := n 1 (by decide)
    by_contra nz
    linarith only [eq,mul_pos pb (b.lt_of_ne (Ne.symm nz)),
      mul_nonneg (add_nonneg ha.hn po.le) (n 7 (by decide))]
  have hz : x t 7 = 0 := by
    have b := n 7 (by decide)
    by_contra nz
    rw [z] at eq
    linarith only [eq,mul_pos (add_pos_of_nonneg_of_pos ha.hn po) (b.lt_of_ne (Ne.symm nz))]
  have zmin : IsLocalMin (fun s => x s 1) t :=
    Eventually.of_forall fun s => z.le.trans (ha.nonneg s 1 (by decide))
  obtain ⟨j,nj,zero,dj⟩ := ha.free_balance t
  have g := zmin.hasDerivAt_eq_zero dj
  rw [az,z] at g
  have b := n 2 (by decide)
  have jz : j = 0 := by linarith only [g,nj,mul_nonneg m ha.he.le,mul_nonneg pd.le b]
  have tz : x t 2 = 0 := by
    by_contra nz
    linarith only [g,nj,mul_nonneg m ha.he.le,mul_pos pd (b.lt_of_ne (Ne.symm nz))]
  have r := ha.totals t
  rw [mass,az,z,tz,zero jz,hz] at r
  linarith only [r,ha.he]

end Absolute
#print axioms Absolute.adp_positive
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
