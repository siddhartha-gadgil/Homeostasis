import NetSlowCoreAbundantFiniteFixed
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

variable {y : ℝ → Species} {w : Species}

open Circuit

def secondSign (q : Fin 11 → ℝ) (η : ℝ) (x : ℝ → Species) : Prop :=
  ∃ V D : Species → ℝ, ContinuousOn V (hull x) ∧ ContinuousOn D (hull x) ∧
    (∀ z ∈ hull x, 0 ≤ D z) ∧ (∀ z ∈ hull x, D z = 0 → exitSpeed q z = 0) ∧
    ∀ t, ∃ p, HasDerivAt (fun s => V (x s)) p t ∧
      p+D (x t) ≤ (x t 0+η*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t

theorem System.no_second_sign (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) :
    ¬ secondSign q (timeScale q v) x := by
  rintro ⟨V,D,cv,cd,nn,det,opp⟩
  apply h.exclude pw (h.first_sign pw st) cv cd nn opp
  intro y tr zero
  apply fixed_path h pw st tr
  obtain ⟨U,W,_,hv,ord,a,b⟩ := durations h.rates
  have l : Times q U W := ⟨hv,ord,a,b⟩
  obtain ⟨c,e⟩ := reading_cont q v U W
  let f := fun s => exitFlux q (y s)
  have d (s) : HasDerivAt f 0 s := by
    rw [← det _ (tr.mem s) (zero s)]
    exact tr.rows (exitFlux q) (exitSpeed q)
      ((continuous_apply 4).comp c) ((continuous_apply 4).comp e)
      (fun t => (Circuit.read_deriv h l t).2 4) s
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have eq (a b : ℝ) (lt : a < b) : f b = f a := by
    obtain ⟨s,_,k⟩ := exists_hasDerivAt_eq_slope _ _ lt cf.continuousOn (fun t _ => d t)
    exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr lt).ne').mp k).symm)
  intro s
  rcases lt_trichotomy s 0 with neg|z|pos
  · exact (eq s 0 neg).symm
  · rw [z]
  exact eq 0 s pos

#print axioms System.no_second_sign
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
