import NetSlowCoreAbundantScaledZero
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

theorem lag_positive (pw : 1 ≤ P) (h : MovingLimit P L q x) : 0 < q 5 := by
  by_contra! l
  have e := le_antisymm l (h.rates.1 5).1
  have v := vanishing pw h.toLimitSystem e
  have d := no_donor h.toLimitSystem e
  have z (s : ℝ) : x s 7 = 0 := by
    have a := (d s).1
    unfold donorPool at a
    linarith only [a,v s,(h.totals s).1]
  have y : x 0 6 = 0 := by
    rcases (h.rates.1 9).1.eq_or_lt with m|m
    · obtain ⟨_,_,b⟩ := h.link m.symm
      simpa [(v 0).1] using b 0
    have c (s : ℝ) : HasDerivAt (fun t => x t 6) (-(q 9*x s 6)) s := by
      have r := h.rows s 2
      have dd (t : ℝ) := (d t).1
      simpa [poolRead,poolDrive,Cut.total,z,dd,(v s).2.2] using r
    have kp : IsCompact (univ.pi (fun _ : Fin 8 => Icc (-1:ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have r := descent (x := x) (V := fun u => (u 6)^2) (D := fun u => 2*q 9*(u 6)^2)
      kp (fun s i _ => abs_le.mp (h.box.2 i s s).1)
      (by fun_prop) (by fun_prop)
      (fun s => by
        convert (c s).pow 2 using 1
        simp
        ring)
      (fun _ => sq_nonneg _) (fun _ => by positivity)
      (fun u eq => (mul_eq_zero.mp eq).resolve_left (by positivity)) 0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp r).resolve_left (by positivity))
  obtain ⟨i,ne⟩ := h.moving pw
  apply ne
  obtain ⟨a,b,c⟩ := v 0
  fin_cases i <;> simp [poolDrive,Cut.total,a,b,c,z,y,(d 0).1,(d 0).2]

#print axioms lag_positive
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
