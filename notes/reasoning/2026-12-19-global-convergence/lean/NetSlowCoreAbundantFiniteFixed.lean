import NetSlowCoreAbundantFiniteRigid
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

namespace Circuit
variable {U V : ℝ}

theorem pooled_complex (rates : q ∈ rateBox P L) (rows : poolEquations q x) (tr : Translate x y)
    (fixed : ∀ s, exitFlux q (y s) = exitFlux q (y 0))
    (pool : ∀ s, donorPool (y s) = donorPool (y 0)) (s : ℝ) :
    y s 5 = y 0 5 := by
  by_cases e : q 6 = 0
  · have z (t) : q 8*donorPool (y t)-y t 5 = 0 := by
      apply hull_eq (a := fun z => q 8*donorPool z-z 5) (b := fun _ => 0)
        (by unfold donorPool; fun_prop) continuous_const _ (tr.mem t)
      intro r
      have a := rows r 4
      simp [poolRead,poolDrive,e] at a
      exact a.unique (hasDerivAt_const _ _)
    have r := z s
    rw [pool s] at r
    linarith only [r,z 0]
  have id : q 5*q 7*q 8 = q 6 := rates.2.2.2.2.2.2.2.2.2
  have a : q 5 ≠ 0 := fun z => e (by rw [← id,z,zero_mul,zero_mul])
  have b : q 7 ≠ 0 := fun z => e (by rw [← id,z,mul_zero,zero_mul])
  have r := fixed s
  simp only [exitFlux,Delay.flux,ite_eq_right a,ite_eq_right e] at r
  exact mul_left_cancel₀ b ((div_left_inj₀ e).mp r)

theorem constant_complex (h : System P L q v x) (tr : Translate x y)
    (fixed : ∀ s, exitFlux q (y s) = exitFlux q (y 0))
    (pool : ∀ s, donorPool (y s) = donorPool (y 0)) (s : ℝ) :
    y s 5 = y 0 5 :=
  pooled_complex h.rates h.rows tr fixed pool s

theorem fixed_path (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (tr : Translate x y)
    (fixed : ∀ s, exitFlux q (y s) = exitFlux q (y 0)) (s : ℝ) : y s = y 0 := by
  obtain ⟨u,v₁,_,hv,ord,a,b⟩ := durations h.rates
  have l : Times q u v₁ := ⟨hv,ord,a,b⟩
  have cr := constant_read h pw l tr fixed
  have e₀ : ∀ s, y s 0 = y 0 0 := cr 0
  have e₁ : ∀ s, y s 1 = y 0 1 := cr 1
  have e₂ : ∀ s, y s 2 = y 0 2 := cr 2
  have pool (s) : donorPool (y s) = donorPool (y 0) := by
    have i : enterFlux q u v₁ (y s) = enterFlux q u v₁ (y 0) := cr 3 s
    rw [(rows_on_hull h l (tr.mem s)).2,(rows_on_hull h l (tr.mem 0)).2,i,fixed s]
  have e₅ := constant_complex h tr fixed pool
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
  have eq (t) : reaction q v (y t) = 0 := by
    have d := tr.rows (fun z => z 7) (reaction q v) (continuous_apply 7)
      (by unfold reaction; fun_prop) h.binding t
    rw [show (fun r => y r 7) = (fun _ : ℝ => y 0 7) from funext e₇] at d
    exact d.unique (hasDerivAt_const _ _)
  obtain ⟨δ,pδ,low⟩ := h.adp_floor pw st
  have pa : 0 < v 0+v 10*y 0 0 := pδ.trans_le (low _ (tr.mem 0))
  have e₆ : y s 6 = y 0 6 := by
    have i := eq s
    have j := eq 0
    unfold reaction at i j
    rw [e₀ s,e₇ s] at i
    exact mul_left_cancel₀ pa.ne' (by linarith only [i,j])
  have e₄ : y s 4 = y 0 4 := by linarith only [(bal s).2,(bal 0).2,e₅ s,e₆,e₇ s]
  funext k
  fin_cases k <;> simp [e₀ s,e₁ s,e₂ s,e₃ s,e₄,e₅ s,e₆,e₇ s]

end Circuit
#print axioms Circuit.fixed_path
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
