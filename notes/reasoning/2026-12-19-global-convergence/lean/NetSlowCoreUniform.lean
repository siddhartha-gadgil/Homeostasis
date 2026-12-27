import NetSlowCoreBox
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut
variable {M : ℝ}

theorem cap_speed (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) :
    capacity k E R ≤ speed k E R*min E R := by
  have u : E*R ≤ (R+E)*min E R := by
    rcases le_total E R with h|h
    · rw [min_eq_left h]
      linarith [sq_nonneg E]
    rw [min_eq_right h]
    linarith [sq_nonneg R]
  unfold speed capacity
  rw [min_mul_of_nonneg _ _ (le_min he.le hr.le),div_mul_eq_mul_div]
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_right _ (add_pos (hk 6) (hk 7)).le
  linarith only [mul_le_mul_of_nonneg_left u (mul_pos (hk 5) (hk 7)).le]

theorem uniform_speed {lo hi : ℝ} (plo : 0 < lo) (ord : lo ≤ hi)
    (pl : 0 < L) (pM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i < 5 ∨ 8 < i → lo ≤ k i ∧ k i ≤ hi) → L ≤ k 6+k 7 →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
        k 8*min E R ≤ M → speed k E R < δ → ClassGlobal k m E R := by
  obtain ⟨σ,ps,h⟩ := SlowCore.box plo ord pl
  refine ⟨min σ (σ/M),lt_min ps (div_pos ps pM),?_⟩
  intro k hk bounds ex E R m he hr hm hy cap slow
  obtain ⟨a,b⟩ := lt_min_iff.mp slow
  apply h k hk bounds ex E R m he hr hm hy a
  apply lt_of_le_of_lt _ ((lt_div_iff₀ pM).mp b)
  linarith only [mul_le_mul_of_nonneg_left (cap_speed hk he hr) (hk 8).le,
    mul_le_mul_of_nonneg_left cap (speed_pos hk he hr).le]

#print axioms uniform_speed
end SlowCore
end
end GlobalEnvZ.Crossing.Net
