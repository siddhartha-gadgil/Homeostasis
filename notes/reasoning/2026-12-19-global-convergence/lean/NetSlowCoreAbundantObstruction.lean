import NetSlowCoreAbundantStationary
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


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

theorem moving_obstruction (pw : 1 ≤ P) {D₀ : AbundantTrial P → Prop} (esc : escapes P D₀) :
    ∃ L > 0, ∃ q x, MovingLimit P L q x ∧ (∃ i, poolDrive q (x 0) 0 i ≠ 0) ∧
      q ∈ closure {r | ∃ u : AbundantTrial P, D₀ u ∧ pooledRates u.rates u.growth u.regulator = r} := by
  obtain ⟨p,f,L,q,x,b,nf,hf,pl,tr,tx,h⟩ := limit_system pw esc
  have g : MovingLimit P L q x :=
    ⟨h,closed_link pw (fun n => (b n).2.1) (fun n => (b n).2.2) hf tx tr⟩
  refine ⟨L,pl,q,x,g,g.moving pw,?_⟩
  apply isClosed_closure.mem_of_tendsto tr
  exact Eventually.of_forall fun n => subset_closure ⟨(p n).toAbundantTrial,(b n).1,rfl⟩

theorem MovingLimit.nonconstant (h : MovingLimit P L q x) (pw : 1 ≤ P) :
    ∃ t, x t ≠ x 0 := by
  by_contra! same
  obtain ⟨i,ne⟩ := h.moving pw
  have d := h.rows 0 i
  have z : HasDerivAt (fun s => poolRead q (x s) i) 0 0 := by
    rw [show (fun s => poolRead q (x s) i) = (fun _ : ℝ => poolRead q (x 0) i)
      from funext fun t => by rw [same t] ]
    exact hasDerivAt_const _ _
  exact ne (d.unique z)

#print axioms moving_obstruction
#print axioms MovingLimit.nonconstant
end
end GlobalEnvZ.Crossing.Net.SlowCore
