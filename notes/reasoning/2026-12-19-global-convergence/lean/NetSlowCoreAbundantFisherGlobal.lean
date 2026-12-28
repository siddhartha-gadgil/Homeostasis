import NetSlowCoreAbundantFisherContinuity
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

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

open PhaseJet.GrowthTest
set_option maxHeartbeats 2000000
theorem pos_cont (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (η σ : ℝ) :
    ContinuousOn (posPotential g v η σ) (hull x) := by
  obtain ⟨δ,pδ,low⟩ := h.adp_floor pw st
  have nz : ∀ z ∈ hull x, amount v z 0 ≠ 0 := fun z hz => (pδ.trans_le (low z hz)).ne'
  have a := ((continuous_apply 0).comp (amount_cont v)).continuousOn (s := hull x)
  have c := ((continuous_apply 7).comp (amount_cont v)).continuousOn (s := hull x)
  have y : Continuous (fun z => η*amount v z 6) := continuous_const.mul
    ((continuous_apply 6).comp (amount_cont v))
  have r : Continuous (fun z => FiniteBinding.slope η (amount v z 0) (amount v z 7) (η*amount v z 6)
      (input q (amount v z))) := by
    simp [FiniteBinding.slope,input,poolDrive,amount]
    fun_prop
  have sc := (((a.mul y.continuousOn).sub ((a.add c).mul (a.log nz))).add a).sub
    ((continuousOn_const (c := η*σ/2)).mul ((r.continuousOn.pow 2).div a nz))
  have bound := propagate g h w pw (v 0) (v 10) (d := δ) low
  obtain ⟨f,j⟩ := signal_cont g v (v 0) (v 10)
  have cost := charge_cont g pw h.rates w f j (S := hull x)
    (fun z hz i => pδ.trans_le (bound z hz i)) η σ
  exact (((sc.sub cost).sub
    (continuousOn_const.mul (continuous_apply 6).continuousOn)).div_const _)


theorem shorter_sign : ShorterSign := by
  intro P L q v x pw h st cmp
  obtain ⟨U,V,hu,hv,ord,a,b⟩ := durations h.rates
  have w : Times q U V := ⟨hv,ord,a,b⟩
  obtain ⟨g⟩ := Circuit.gains pw h.rates hu hv
  rcases (h.nonneg 10).eq_or_lt with z|p
  · exact ⟨linPotential g v (timeScale q v) _,(lin_cont g v _ _).continuousOn,
      lin_inequality g h w pw cmp z.symm⟩
  exact ⟨posPotential g v (timeScale q v) _,pos_cont g h w pw st _ _,
    pos_inequality g h w pw cmp st p⟩

theorem exit_global (pw : 1 ≤ P) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → exitRegion k (k 9) → Cut.ClassGlobal k m E R :=
  exit_global_of_sign shorter_sign pw

theorem three_regimes (pw : 1 ≤ P) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → ((k 0 ≤ k 10 ∧ k 4 ≤ k 10 ∧ (k 0 ≤ k 4 ∨ k 2 ≤ k 4 ∨ k 4 ≤ 2*k 3)) ∨
        ((k 4+k 10 ≤ k 9 ∨ k 1+k 2 ≤ k 9+k 10) ∧ (k 0 ≤ 6*k 4 ∨ k 2 ≤ k 4 ∨ k 4 ≤ 2*k 3))) → Cut.ClassGlobal k m E R := by
  obtain ⟨H,ph,first⟩ := full_comparison_global pw
  obtain ⟨J,_,last⟩ := exit_global pw
  refine ⟨max H J,ph.trans_le (le_max_left _ _),?_⟩
  intro k m E R hk w a b c d n o he hr hm hy big test
  have f := first hk w a b c d n o he hr hm hy
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) he.le).trans big)
  rcases test with cat|⟨esc|total,reg⟩
  · exact f (Or.inl cat)
  · exact f (Or.inr ⟨esc,reg⟩)
  exact last hk w a b c d n o he hr hm hy
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) he.le).trans big) ⟨total,reg⟩

end Fisher
#print axioms Fisher.three_regimes
#print axioms Fisher.pos_cont
#print axioms Fisher.shorter_sign
#print axioms Fisher.exit_global
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
