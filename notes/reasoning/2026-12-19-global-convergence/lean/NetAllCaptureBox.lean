import NetAllCaptureRange
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

theorem box {lo hi M : ℝ} (plo : 0 < lo) (ord : lo ≤ hi) (pM : 0 < M) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i ≠ 5 → i ≠ 8 → lo ≤ k i ∧ k i ≤ hi) →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
        k 8*R ≤ M → k 5*E < σ → ClassGlobal k m E R := by
  let a : Nine.Rates := fun _ => min lo 1
  let b : Nine.Rates := fun _ => max hi 1
  have ab : a ≤ b := fun _ => (min_le_left _ _).trans (ord.trans (le_max_left _ _))
  have pos (j : Nine.Rates) (hj : j ∈ Icc a b) (i : Fin 11) : 0 < j i :=
    (lt_min plo zero_lt_one).trans_le (hj.1 i)
  have cont : ContinuousOn (fun j => cutoff j M) (Icc a b) :=
    fun j hj => (continuous_cutoff (pos j hj) pM).continuousWithinAt
  obtain ⟨j,hj,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) cont
  refine ⟨cutoff j M,cutoff_pos (pos j hj) pM,?_⟩
  intro k hk bounds E R m he hr hm hy cap small
  have mem : firstOrder k ∈ Icc a b := by
    have both (i : Fin 11) : a i ≤ firstOrder k i ∧ firstOrder k i ≤ b i := by
      by_cases h5 : i = 5
      · simp [firstOrder,h5,a,b]
      by_cases h8 : i = 8
      · simp [firstOrder,h8,a,b]
      obtain ⟨u,v⟩ := bounds i h5 h8
      simp only [firstOrder,Function.update_of_ne h8,Function.update_of_ne h5]
      exact ⟨(min_le_left _ _).trans u,v.trans (le_max_left _ _)⟩
    exact ⟨fun i => (both i).1,fun i => (both i).2⟩
  exact bounded hk he hr hm hy cap (small.trans_le (mn mem))

#print axioms box
end AllCapture
end
end GlobalEnvZ.Crossing.Net
