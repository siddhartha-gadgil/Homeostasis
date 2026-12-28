import NetSlowCoreAxisPairTranslate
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


open Critical.Copy
variable {ν δ : ℝ}

theorem PairFrame.error (fr : PairFrame k p ν B M S) (h : PairTest k m E p ν B d S)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (a : ℝ) (i : Copy.Row) :
    let r := normScale k M p (u-v)
    let X := translated (Copy.lift k (u-v)) r a
    |pairVelocity k m E R M p u v i -
      Copy.flow k (k 5*u 4) (k 5*v 3) (Copy.D k (u-v)/r) 0 X i| ≤ d := by
  intro r X
  have b := fr.bound u hu v hv
  have pr : 0 < r := b.pos
  have rate : |pairRate k m E R M p u v/r| ≤ d/2 := by
    rw [abs_div,abs_of_pos pr,div_le_iff₀ pr]
    exact fr.rate h hk hm hs hu hv
  have l : |Copy.lift k (u-v) i/r| ≤ 1 := by
    rw [abs_div,abs_of_pos pr,div_le_iff₀ pr,one_mul]
    exact b.row i
  have cost : |(m+pairRate k m E R M p u v/r)*(Copy.lift k (u-v) i/r)| ≤ d/4+d/2 := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) l).trans
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg hm]
    exact add_le_add h.sm rate
  have z : |Copy.feedback k u v/r| ≤ d/4 := by
    rw [abs_div,abs_of_pos pr,div_le_iff₀ pr]
    apply (h.feedback hk hs hu hv b).trans
    linarith only [mul_le_mul_of_nonneg_right h.sp (mul_pos h.pd pr).le]
  let F := Copy.flow k (k 5*u 4) (k 5*v 3) (Copy.D k (u-v)/r)
  have gap : |F (Copy.feedback k u v/r) X i-F 0 X i| ≤ d/4 := by
    have pd := h.pd
    fin_cases i <;> norm_num [F,Copy.flow] <;> first | exact z | positivity
  have eq : pairVelocity k m E R M p u v i =
      F (Copy.feedback k u v/r) X i -
      (m+pairRate k m E R M p u v/r)*(Copy.lift k (u-v) i/r) := by
    unfold F X
    rw [translate_flow]
    rfl
  rw [eq,sub_right_comm]
  exact (abs_sub _ _).trans ((add_le_add gap cost).trans (by linarith))

#print axioms PairFrame.error
end
end GlobalEnvZ.Crossing.Net.SlowCore
