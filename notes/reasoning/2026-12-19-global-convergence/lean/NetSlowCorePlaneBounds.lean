import NetSlowCorePlaneRange
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

theorem head_le {L : ℝ} (hk : ∀ i, 0 < k i) :
    headroom k (radius k L) ≤ ceiling k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  have pk := Cut.factor_pos hk
  have a : 0 ≤ ceiling k - Growth.Y k := by
    unfold ceiling
    dsimp only
    rw [add_sub_cancel_left]
    positivity
  unfold headroom
  linarith only [mul_le_of_le_one_right a (show radius k L ≤ 1 from min_le_left _ _)]

theorem missing_exit {L : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R) (pl : 0 < L)
    (phi : 0 < hi) (v : k 8*E ≤ hi)
    (slow : k 7 < cutoff k L) (sm : k 7 < cutoff k L/hi)
    (fail : ¬ ClassGlobal k m E R) :
    k 6+k 7 < L ∧ k 5*R < L+k 5*E+k 5*ceiling k := by
  have miss : ¬(L ≤ k 6+k 7 ∨ L ≤ reserve k E R L) := by
    intro ex
    apply fail
    refine global_reserve hk he hr hm hy pl ex (lt_of_le_of_lt (min_le_left _ _) slow) ?_
    have a : capacity k E R ≤ k 7*E :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 7).le)
    linarith only [(lt_div_iff₀ phi).mp sm,mul_le_mul_of_nonneg_left a (hk 8).le,
      mul_le_mul_of_nonneg_left v (hk 7).le]
  push Not at miss
  unfold reserve at miss
  refine ⟨miss.1,?_⟩
  linarith only [miss.2,mul_le_mul_of_nonneg_left (head_le (L := L) hk) (hk 5).le]

#print axioms missing_exit
end SlowCore
end
end GlobalEnvZ.Crossing.Net
