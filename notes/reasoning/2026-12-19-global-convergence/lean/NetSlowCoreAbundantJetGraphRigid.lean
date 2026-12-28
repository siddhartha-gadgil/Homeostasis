import NetSlowCoreAbundantJetGraphFixed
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

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}

variable {y : ℝ → Species}

theorem graph_rigid (h : MovingLimit P L q x) (pw : 1 ≤ P)
    (r : FilterRows q U V x X) (c : Continuous X)
    (a : Rep x X (A₁ q U V) (fun s => factor q*x s 0))
    (b : Rep x X (Y₁ q U V) (fun s => factor q*x s 6))
    (tr : Translate x y) (eq : ∀ s, X (y s) = X (y 0)) (s : ℝ) : y s = 0 := by
  have p := (denom_pos pw h.rates).1
  obtain ⟨_,_,pc,_,pf,_⟩ := box_positive pw h.rates
  have e₀ (t) : y t 0 = y 0 0 :=
    mul_left_cancel₀ p.ne' (a.fixed (F := fun z => factor q*z 0) c (by fun_prop) tr eq t)
  have e₆ (t) : y t 6 = y 0 6 :=
    mul_left_cancel₀ p.ne' (b.fixed (F := fun z => factor q*z 6) c (by fun_prop) tr eq t)
  have e₁ (t) : y t 1 = y 0 1 :=
    mul_left_cancel₀ (mul_pos pc pf).ne'
      (r.z.fixed (F := fun z => q 2*q 4*z 1) c (by fun_prop) tr eq t)
  have e₂ (t) : y t 2 = y 0 2 :=
    mul_left_cancel₀ pf.ne' (r.t.fixed (F := fun z => q 4*z 2) c (by fun_prop) tr eq t)
  have pool := r.pool.fixed (F := donorPool) c (by unfold donorPool; fun_prop) tr eq
  have fixed := r.j.fixed (F := exitFlux q) c
    ((continuous_apply 4).comp (reading_cont q q 0 0).1) tr eq
  have e₅ := pooled_complex h.rates h.rows tr fixed pool
  have e₃ (t) : y t 3 = y 0 3 := by
    have r := pool t
    unfold donorPool at r
    linarith only [r,e₅ t]
  have bal (t) : balanced (y t) := by
    have cl : IsClosed {z : Species | balanced z} := by
      simp only [balanced,ofPred_and]
      apply IsClosed.inter <;> exact isClosed_eq (by fun_prop) continuous_const
    apply closure_minimal _ cl (tr.mem t)
    rintro _ ⟨a,rfl⟩
    exact h.totals a
  have e₇ (t) : y t 7 = y 0 7 := by
    linarith only [(bal t).1,(bal 0).1,e₀ t,e₁ t,e₂ t,e₃ t,e₅ t]
  have same (t) : y t = y 0 := by
    have e₄ : y t 4 = y 0 4 := by linarith only [(bal t).2,(bal 0).2,e₅ t,e₆ t,e₇ t]
    funext k
    fin_cases k <;> simp [e₀ t,e₁ t,e₂ t,e₃ t,e₄,e₅ t,e₆ t,e₇ t]
  have st (i) : poolDrive q (y s) 0 i = 0 := by
    have d := tr.rows (fun z => poolRead q z i) (fun z => poolDrive q z 0 i)
      ((pool_read_cont i).comp (continuous_const.prodMk continuous_id))
      ((pool_drive_cont i).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun t => h.rows t i) s
    rw [show (fun t => poolRead q (y t) i) = (fun _ => poolRead q (y 0) i) from
      funext fun t => congrArg (fun z => poolRead q z i) (same t)] at d
    exact d.unique (hasDerivAt_const _ _)
  obtain ⟨φ,hφ,e⟩ := h.graph
  apply static_zero pw h.rates st (bal s)
  · apply closure_minimal (s := range x) (t := {z : Species | z 0*z 6 ≤ 0}) _
      (isClosed_le (by fun_prop) continuous_const) (tr.mem s)
    rintro _ ⟨t,rfl⟩
    exact split_sign hφ (e t)
  intro m z
  obtain ⟨D,_,bound⟩ := h.link m
  have l : |y s 6| ≤ D*|y s 0| := by
    apply closure_minimal (s := range x) (t := {z : Species | |z 6| ≤ D*|z 0|}) _
      (isClosed_le (by fun_prop) (by fun_prop)) (tr.mem s)
    rintro _ ⟨t,rfl⟩
    exact bound t
  simpa [z] using l

end PhaseJet
#print axioms PhaseJet.graph_rigid
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
