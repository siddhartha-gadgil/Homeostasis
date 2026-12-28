import NetSlowCoreRapidGlobal
import NineEquilibrium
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


theorem positive_reference (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R) :
    ∃ v, Growth.PositiveSteady k m E R v ∧ envzCons v = ![E,R] := by
  rcases hm.eq_or_lt with e|e
  · subst m
    exact Nine.closed_exists_pos hk he (hy rfl)
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk e he hr
  exact ⟨v,hp,Critical.equilibrium_totals e _ hp.2⟩

/-- For fixed nucleotide and removal rates, slow effective transfer suffices
uniformly over both totals, all growth rates and all transfer and removal binding rates. -/
theorem all_supply (hk : ∀ i, 0 < k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      speed j E R < δ → Cut.ClassGlobal j m E R := by
  have pr := rapid_pos hk
  obtain ⟨δ,pδ,run⟩ := bounded_growth hk (by positivity : 0 < 7*rapidRate k)
  refine ⟨min 1 δ,lt_min zero_lt_one pδ,?_⟩
  intro j hj eq E R m he hr hm hy small
  obtain ⟨one,slow⟩ := lt_min_iff.mp small
  rcases le_or_gt m (7*rapidRate k) with mb|fast
  · obtain ⟨v,hp,tp⟩ := positive_reference hj he hr hm hy
    exact run j hj eq E R m he hr hm mb hy v hp tp slow
  have r (i : Nine.Rates) : rapidRate (seven i) = rapidRate i := by simp [rapidRate,seven]
  rw [← r k,← eq,r] at fast
  exact rapid_global hj he hr fast one.le

#print axioms positive_reference
#print axioms all_supply

end
end GlobalEnvZ.Crossing.Net.SlowCore
