import NetSlowCoreAbundantInstant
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

theorem lag_floor (pw : 1 ≤ P) :
    ∃ δ > 0, ∃ A B : ℝ, ∀ p : AbundantTrial P,
      A*p.sensor ≤ p.regulator → B < p.rates 8*p.sensor →
      δ ≤ transferLag p.rates p.regulator := by
  by_contra! bad
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have many (n : ℕ) : escapes P (fun p => transferLag p.rates p.regulator < e n) := by
    intro A B
    obtain ⟨p,a,b,d⟩ := bad (e n) (by unfold e; positivity) A B
    exact ⟨p,d,a,b⟩
  choose p Φ h using fun n => escaping_path pw (many n) n
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x,hx,φ,hφ,g,f,nf,hf,tx⟩ := split_limit (P := P) (Φ := Φ)
    (X := fun n => (p n).deviation) te
    (Eventually.of_forall fun n => ⟨(p n).box,(h n).1,(h n).2.2.2.2⟩)
  have big := fun n => (h n).2.2.1
  have high := fun n => (h n).2.2.2.1
  obtain ⟨L,_,q,hq,r,nr,rf,tr⟩ := param_cluster pw big hf
  have tend := fun t i => (tx t i).mono_left rf
  have u : LimitSystem P L q x := ⟨hq,hx,⟨φ,hφ,g⟩,balanced_limit tend,
    pool_limit pw big (rf.trans hf) hx tend tr⟩
  have v : MovingLimit P L q x := ⟨u,closed_link pw big high (rf.trans hf) tend tr⟩
  have z : q 5 ≤ 0 := le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp tr 5)
    (te.mono_left (rf.trans hf)) (Eventually.of_forall fun n => (h n).2.1.le)
  exact (lag_positive pw v).not_ge z

#print axioms lag_floor
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
