import NetSlowCoreAbundantLag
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



theorem abundant_reduction (pw : 1 ≤ W) :
    ∃ L > 0, ∀ δ : ℝ, 0 < δ → ∃ A ≥ (1:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) → A*E ≤ R →
      ¬ Cut.ClassGlobal k m E R →
      0 < transferTime k R ∧ 4*transferTime k R ≤ transferLag k R ∧
      transferLag k R ≤ L ∧ Growth.Y k ≤ δ*R ∧
      ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
        ∀ u ∈ S, (1-δ)*R ≤ u 4 ∧ |captureError R u| ≤ δ*E ∧
        ∀ v ∈ S, ∀ M : ℝ, |u 3-v 3| ≤ M → |u 4-v 4| ≤ M →
          |captureError R u-captureError R v| ≤ δ*M := by
  obtain ⟨B,pB,free⟩ := abundant_free pw
  obtain ⟨s,ps,slow⟩ := uniform_slow_transfer pw
  refine ⟨3/s,by positivity,?_⟩
  intro δ pd
  refine ⟨max 1 ((B+1)/δ),le_max_left _ _,?_⟩
  intro k m E R hk w o he hr hm hy big bad
  have le : E ≤ R := by
    simpa using (mul_le_mul_of_nonneg_right (le_max_left 1 ((B+1)/δ)) he.le).trans big
  have h := (mul_le_mul_of_nonneg_right (le_max_right 1 ((B+1)/δ)) he.le).trans big
  rw [div_mul_eq_mul_div,div_le_iff₀ pd] at h
  have f : B*E ≤ δ*R := by linarith only [h,he]
  have fast : s ≤ speed k E R := le_of_not_gt fun h => bad (slow hk w o he hr hm hy h)
  obtain ⟨pt,tl,ls⟩ := abundant_lag hk hr le ps fast
  obtain ⟨y,bound⟩ := free hk w o he hr hm hy bad
  refine ⟨pt,tl,ls,y.trans f,?_⟩
  intro S hs hw u hu
  have b := bound S hs hw
  refine ⟨by linarith only [b u hu,f],?_,?_⟩
  · have z : |u 3-u 3| ≤ 0 := by simp
    exact (capture_error hr hs b hu hu z (by simp)).1.trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr f) he.le)
  intro v hv M dp dr
  exact (capture_error hr hs b hu hv dp dr).2.trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr (by linarith only [h]))
      ((abs_nonneg _).trans dp))

#print axioms abundant_reduction
end
end GlobalEnvZ.Crossing.Net.SlowCore
