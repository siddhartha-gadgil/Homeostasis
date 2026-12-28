import NetSlowCoreAbundantFiniteTangent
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

open Circuit

def firstSign (η : ℝ) (x : ℝ → Species) : Prop :=
  ∃ W : Species → ℝ, ContinuousOn W (hull x) ∧ ∀ t,
    ∃ p ≥ (x t 0+η*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t,
      HasDerivAt (fun s => W (x s)) p t

theorem System.first_sign (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) : firstSign (timeScale q v) x := by
  obtain ⟨U,V,hu,hv,ord,a,b⟩ := durations h.rates
  have w : Times q U V := ⟨hv,ord,a,b⟩
  obtain ⟨g⟩ := gains pw h.rates hu hv
  rcases (h.nonneg 10).eq_or_lt with z|p
  · exact ⟨linearPotential g v _,(linear_cont g v _).continuousOn,
      linear_inequality g h w pw z.symm⟩
  exact ⟨potential g v _,potential_cont g h w pw st _,inequality g h w pw st p⟩

theorem signed_limit (pw : 1 ≤ P) {D₀ : AbundantTrial P → Prop}
    (esc : ∀ A : ℝ, ∃ u : AbundantTrial P, D₀ u ∧ A*u.sensor ≤ u.regulator ∧
      u.rates 8*u.sensor ≤ C) :
    ∃ (p : ℕ → AbundantPath P) (f : Filter ℕ) (L : ℝ) (q v : Fin 11 → ℝ) (x : ℝ → Species),
    (∀ n : ℕ, D₀ (p n).toAbundantTrial ∧ (n:ℝ)*(p n).sensor ≤ (p n).regulator ∧
      (p n).rates 8*(p n).sensor ≤ C) ∧
    f.NeBot ∧ f ≤ atTop ∧ 0 < L ∧ Tendsto (fun n => (p n).params) f (𝓝 q) ∧
    Tendsto (fun n => values (p n)) f (𝓝 v) ∧
    (∀ t i, Tendsto (fun n => (p n).deviation t i) f (𝓝 (x t i))) ∧ System P L q v x ∧
    firstSign (timeScale q v) x := by
  obtain ⟨p,f,L,q,v,x,b,nf,hf,pl,tr,tv,tx,h⟩ := extract pw esc
  have st := reference_limit pw (fun n => (b n).2.1) (fun n => (b n).2.2) hf tr tv
  exact ⟨p,f,L,q,v,x,b,nf,hf,pl,tr,tv,tx,h,h.first_sign pw st⟩

#print axioms System.first_sign
#print axioms signed_limit
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
