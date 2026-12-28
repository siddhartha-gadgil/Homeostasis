import NetSlowCoreCapacityGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}

theorem effective_global (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*capacity j E R ≤ M*j 7 → speed j E R < δ → j 8*capacity j E R < δ →
      Cut.ClassGlobal j m E R := by
  obtain ⟨L,pl,run⟩ := capacity_global hk pm
  refine ⟨cutoff k L,positive hk pl,?_⟩
  intro j hj eq E R m he hr hm hy cap slow small
  rcases lt_or_ge (j 7) L with l|l
  · exact run j hj eq E R m he hr hm hy cap l
  have e : cutoff j L = cutoff k L := by rw [← cutoff_eq hj,eq,cutoff_eq hk]
  rw [← e] at slow small
  exact SlowCore.global hj he hr hm hy pl (by linarith only [l,hj 6]) slow small

theorem smaller_pool (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*min E R ≤ M → speed j E R < δ → Cut.ClassGlobal j m E R := by
  obtain ⟨σ,ps,run⟩ := effective_global hk pm
  refine ⟨min σ (σ/M),lt_min ps (div_pos ps pm),?_⟩
  intro j hj eq E R m he hr hm hy cap slow
  obtain ⟨a,b⟩ := lt_min_iff.mp slow
  have h : j 8*capacity j E R ≤ speed j E R*M := by
    linarith only [mul_le_mul_of_nonneg_left (cap_speed hj he hr) (hj 8).le,
      mul_le_mul_of_nonneg_left cap (speed_pos hj he hr).le]
  apply run j hj eq E R m he hr hm hy _ a (h.trans_lt ((lt_div_iff₀ pm).mp b))
  rw [mul_comm M]
  exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pm.le)

#print axioms effective_global
#print axioms smaller_pool
end
end GlobalEnvZ.Crossing.Net.SlowCore
