import NetSlowCoreAbundantDelayClose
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


namespace Delay
variable {q : Fin 11 → ℝ} {φ : ℝ → ℝ}

theorem delayed_zero (pw : 1 ≤ P) (h : MovingLimit P L q x) (cond : sector q) (s : ℝ) :
    x s 0 = 0 ∧ x s 1 = 0 ∧ x s 2 = 0 ∧ donorPool (x s) = 0 ∧ x s 5 = 0 ∧ x s 7 = 0 := by
  obtain ⟨a,z⟩ := delayed_vanishing pw h cond s
  obtain ⟨_,_,pc,_,pf,_⟩ := box_positive pw h.rates
  have t : x s 2 = 0 := (mul_eq_zero.mp
    (show q 4*x s 2 = 0 from congrFun z 3)).resolve_left pf.ne'
  have r : atpRate q (x s) = 0 := (mul_eq_zero.mp
    (show q 4*atpRate q (x s) = 0 from congrFun z 4)).resolve_left pf.ne'
  have b : x s 1 = 0 := by simpa [atpRate,t,pc.ne'] using r
  have j : flux q (x s) = 0 := congrFun z 0
  have v : fluxRate q (x s) = 0 := congrFun z 1
  have l := Instant.lag_positive pw h
  have d := (filter_rows h.toLimitSystem l s).2.2
  rw [j,v,mul_zero,mul_zero,add_zero] at d
  have e : x s 5 = 0 := by
    by_cases τ : q 6 = 0
    · have k := h.rows s 4
      simp [poolDrive,poolRead,τ,d] at k
      simpa using k.unique (hasDerivAt_const _ _)
    have id : q 5*q 7*q 8 = q 6 := h.rates.2.2.2.2.2.2.2.2.2
    have g : q 7 ≠ 0 := fun eq => τ (by simpa [eq] using id.symm)
    simpa [flux,τ,g] using j
  refine ⟨a,b,t,d,e,?_⟩
  unfold donorPool at d
  linarith only [(h.totals s).1,a,b,t,d]

theorem exclude (pw : 1 ≤ P) (h : MovingLimit P L q x) (cond : sector q) : False := by
  have r := delayed_zero pw h cond
  have t (s) := (r s).2.2.1
  have d (s) := (r s).2.2.2.1
  have z (s) := (r s).2.2.2.2.2
  have y : x 0 6 = 0 := by
    rcases (h.rates.1 9).1.eq_or_lt with m|m
    · obtain ⟨_,_,b⟩ := h.link m.symm
      simpa [(r 0).1] using b 0
    have c (s : ℝ) : HasDerivAt (fun t => x t 6) (-(q 9*x s 6)) s := by
      simpa [poolRead,poolDrive,Cut.total,z,d,t] using h.rows s 2
    have kp : IsCompact (univ.pi (fun _ : Fin 8 => Icc (-1:ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have g := Instant.descent (x := x) (V := fun u => (u 6)^2) (D := fun u => 2*q 9*(u 6)^2)
      kp (fun s i _ => abs_le.mp (h.box.2 i s s).1)
      (by fun_prop) (by fun_prop)
      (fun s => by
        convert (c s).pow 2 using 1
        simp
        ring)
      (fun _ => sq_nonneg _) (fun _ => by positivity)
      (fun u eq => (mul_eq_zero.mp eq).resolve_left (by positivity)) 0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (by positivity))
  obtain ⟨i,ne⟩ := h.moving pw
  obtain ⟨a,b,_,_,c,_⟩ := r 0
  apply ne
  fin_cases i <;> simp [poolDrive,Cut.total,a,b,c,d,t,z,y]

#print axioms delayed_zero
#print axioms exclude
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore
