import NetPartitionCont
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

theorem fee_scale (p : Species) (l d i n z a : ℝ) (v : Vec) :
    fee p l d i n z (a • v) = a • fee p l d i n z v := by
  have h := add_fee p l d i n z 1 0 0
  rw [one_smul,add_zero,one_smul] at h
  have e : fee p l d i n z 0 = 0 := by
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  simpa only [zero_add,e] using add_fee p l d i n z a 0 v

theorem splice_scale (t l i n z a : ℝ) (v u : Vec) :
    splice t (a • u) (last l i n z (a • v)) =
    a • splice t u (last l i n z v) := by
  ext j; fin_cases j <;> simp [splice,last,RatioCube.Load.last] <;> ring

theorem hom (t l d i n z m M o r y b : ℝ) (p : Species) (v : Vec) (a : ℝ) :
    augmented t l d i n z m M o r y b p (a • v) = a^2*augmented t l d i n z m M o r y b p v := by
  have e : motion p t l d m M o (r*amount p) (y*amount p) (a • v) =
      a • motion p t l d m M o (r*amount p) (y*amount p) v := by
    ext j; fin_cases j <;> simp [motion] <;> ring
  have pair (u w : Vec) : pairing (a • u) (a • w) = a^2*pairing u w := by
    simp [pairing]
    ring
  unfold augmented loss priceAt
  rw [e,fee_scale,splice_scale,pair]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem neighborhood {t l d i n z m M o r y b : ℝ}
    (h : ∀ v : Vec, ((v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2+(v 4)^2+(v 5)^2)/10^11 ≤
      loss sample t l d i n z m M o (r*800) (y*800) v + b*(v 5)^2) :
    ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ augmented t l d i n z m M o r y b p v := by
  apply tube _ (cont _ _ _ _ _ _ _ _ _ _ _ _) (hom _ _ _ _ _ _ _ _ _ _ _ _)
  intro v ne
  unfold augmented
  rw [show amount sample = 800 by norm_num [amount,sample]]
  apply lt_of_lt_of_le _ (h v)
  apply div_pos _ (by norm_num)
  by_contra! e
  apply ne
  ext j
  fin_cases j <;> norm_num <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2),
    sq_nonneg (v 3),sq_nonneg (v 4),sq_nonneg (v 5)]

#print axioms neighborhood
end Partition
end
end GlobalEnvZ.Crossing.Net
