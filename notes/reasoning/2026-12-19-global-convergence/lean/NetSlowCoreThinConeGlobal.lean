import PaperSlow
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


set_option maxHeartbeats 2800000 in
theorem cone_global (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ →
      (2*exitSlope P*speed k E R ≤ k 6+k 7 ∨
       (speed k E R = k 7 ∧ ∀ S, Core k m E R S → ∀ z ∈ S,
        2*exitSlope P*speed k E R ≤ k 5*(z 4+z 3))) →
      Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,run⟩ := cone_core pp
  refine ⟨δ,pδ,?_⟩
  intro k m E R hk w o he hr pm slow ex
  apply Cut.class_global hk he hr pm.le (fun h => False.elim (pm.ne' h))
  intro S hs _
  apply run hk w o he hr pm slow S hs
  exact ex.imp_right (fun h => ⟨h.1,h.2 S hs⟩)

#print axioms cone_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
