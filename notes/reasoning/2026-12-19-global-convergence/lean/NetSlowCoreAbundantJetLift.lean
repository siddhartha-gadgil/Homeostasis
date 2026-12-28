import NetSlowCoreAbundantJetTail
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

theorem tail_deriv (h : System P L q v x) (w : Times q U V) (t : ℝ) :
    HasDerivAt (fun s => tail q U V (x s))
      (-factor q*x t 7-offset q*exitFlux q (x t)-q 9*tail q U V (x t)) t := by
  obtain ⟨_,dj,dH,pool,_,stage⟩ := stages h w.hv w.ord w.add w.mul t
  have r := Circuit.read_deriv h w t
  have dz : HasDerivAt (fun s => x s 1) (Circuit.speed q v U V (x t) 1) t := r.2 1
  have dt : HasDerivAt (fun s => x s 2) (Circuit.speed q v U V (x t) 2) t := r.2 2
  have b : x t 0+x t 1+x t 2+donorPool (x t)+x t 7 = 0 := by
    unfold donorPool
    linarith only [(h.totals t).1]
  have g := tail_balance w b (j := exitFlux q (x t)) (z₁ := Circuit.speed q v U V (x t) 1)
    (t₁ := Circuit.speed q v U V (x t) 2) rfl rfl rfl pool stage
  unfold tail
  rw [← eq_sub_iff_add_eq.mpr g]
  exact ((((dz.const_mul (q 2*q 4)).add (((dt.const_mul (q 4)).add
      (dH.const_mul (q 3+q 4))).const_mul (q 1+q 2+q 0))).add
      (dH.const_mul (q 2*(q 0-q 3)))).add (dj.const_mul (factor q*U*V)))

theorem lift_deriv (h : System P L q v x) (pw : 1 ≤ P) (w : Times q U V) (t : ℝ) :
    HasDerivAt (fun s => lift q U V (x s))
      (exitFlux q (x t)-q 9*lift q U V (x t)) t := by
  have pd := (denom_pos pw h.rates).2
  have r := tail_deriv h w t
  have dH := (stages h w.hv w.ord w.add w.mul t).2.2.1
  have dy : HasDerivAt (fun s => x s 6+x s 7)
      (exitFlux q (x t)-q 10*x t 7-q 9*(x t 6+x t 7)) t := by
    convert (h.rows t 2).sub dH using 1
    · funext s; simp [poolRead,Cut.total]
    simp [poolDrive,Cut.total]
    ring
  convert (((dy.const_mul (factor q)).sub (r.const_mul (q 10))).div_const (denom q)) using 1
  all_goals try rfl
  unfold lift
  field_simp
  unfold denom
  ring

theorem realize (h : System P L q v x) (pw : 1 ≤ P) (w : Times q U V) :
    ∃ X, Continuous X ∧ Chain x X ∧ (∀ z, X z 0 = lift q U V z) ∧
      ∀ t, exitFlux q (x t) = q 9*X (x t) 0+X (x t) 1 := by
  obtain ⟨X,c,l,e⟩ := Reading.chain h w (lift_reading q U V)
  refine ⟨X,c,l,e,?_⟩
  intro t
  have a : HasDerivAt (fun s => X (x s) 0) (X (x t) 1) t := l t 0
  simp only [e] at a ⊢
  linarith only [a.unique (lift_deriv h pw w t)]

end PhaseJet
#print axioms PhaseJet.realize
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
