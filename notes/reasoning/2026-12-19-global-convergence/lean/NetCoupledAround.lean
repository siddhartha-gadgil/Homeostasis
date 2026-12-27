import NetCoupledCont
import NetCoupledGap
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

theorem central (l m o D I N r y : ℝ) (v : Vec) :
    cost sample l m o D I N r y v =
      diss (blend l) l m o D I N r y (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  unfold cost
  rw [at_sample]
  generalize blend l = q
  norm_num [bill,diss,flow,sample,work]
  ring

def tested (l m o D I N r y : ℝ) (p : Species) :=
  ∀ v, 0 ≤ cost p l m o D I N (r*amount p) (y*amount p) v

theorem neighborhood {l m o D I N r y b : ℝ}
    (h : margin b (blend l) l m o D I N (r*800) (y*800)) :
    ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ augmented l m o D I N r y b p v := by
  apply tube _ (cont _ _ _ _ _ _ _ _ _) (hom _ _ _ _ _ _ _ _ _)
  intro v ne
  unfold augmented
  rw [central,show amount sample = 800 by norm_num [amount,sample]]
  apply lt_of_lt_of_le _ (h _ _ _ _ _ _)
  apply div_pos _ (by norm_num)
  by_contra! e
  apply ne
  ext i
  fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2),
    sq_nonneg (v 3),sq_nonneg (v 4),sq_nonneg (v 5)]

theorem ordinary {l m o D I N r y : ℝ}
    (h : margin 0 (blend l) l m o D I N (r*800) (y*800)) :
    ∀ᶠ p in 𝓝 sample, tested l m o D I N r y p := by
  filter_upwards [neighborhood h] with p hp
  intro v
  simpa only [augmented,zero_mul,add_zero] using hp v

theorem special {l : ℝ} (h : margin 1 (blend l) l 0 1 0 0 0 (0*800) (1*800)) :
    ∀ᶠ p in 𝓝 sample, tested l 0 1 0 0 0 0 1 p := by
  have pos : ∀ᶠ p in 𝓝 sample, ∀ i, 0 < p i := by
    apply eventually_all.mpr
    intro i
    have a : ContinuousAt (fun p : Species => p i) sample := (continuous_apply i).continuousAt
    exact a.eventually (lt_mem_nhds (show 0 < sample i by fin_cases i <;> norm_num [sample]))
  filter_upwards [neighborhood h,pos] with p hp pp
  intro v
  simp only [augmented,zero_mul,one_mul] at hp ⊢
  exact quotient pp l hp v

#print axioms special

theorem blend0 : blend 0 = low := by simp [blend,low]
theorem blend1 : blend 1 = high := by simp [blend,high]

def bundle (p : Species) :=
  tested 0 0 1 0 0 0 0 0 p ∧
  tested 0 0 1 0 0 0 1 0 p ∧
  tested 0 0 1 0 0 0 0 1 p ∧
  tested 0 1 80 0 0 0 0 0 p ∧
  tested 0 1 80 12 0 0 0 0 p ∧
  tested 0 1 80 0 12 0 0 0 p ∧
  tested 0 1 80 0 0 12 0 0 p ∧
  tested 0 1 80 0 0 0 1 0 p ∧
  tested 0 1 80 12 0 0 1 0 p ∧
  tested 0 1 80 0 12 0 1 0 p ∧
  tested 0 1 80 0 0 12 1 0 p ∧
  tested 0 1 80 0 0 0 0 1 p ∧
  tested 0 1 80 12 0 0 0 1 p ∧
  tested 0 1 80 0 12 0 0 1 p ∧
  tested 0 1 80 0 0 12 0 1 p ∧
  tested 1 0 1 0 0 0 0 0 p ∧
  tested 1 0 1 0 0 0 1 0 p ∧
  tested 1 0 1 0 0 0 0 1 p ∧
  tested 1 1 80 0 0 0 0 0 p ∧
  tested 1 1 80 12 0 0 0 0 p ∧
  tested 1 1 80 0 12 0 0 0 p ∧
  tested 1 1 80 0 0 12 0 0 p ∧
  tested 1 1 80 0 0 0 1 0 p ∧
  tested 1 1 80 12 0 0 1 0 p ∧
  tested 1 1 80 0 12 0 1 0 p ∧
  tested 1 1 80 0 0 12 1 0 p ∧
  tested 1 1 80 0 0 0 0 1 p ∧
  tested 1 1 80 12 0 0 0 1 p ∧
  tested 1 1 80 0 12 0 0 1 p ∧
  tested 1 1 80 0 0 12 0 1 p

theorem nearby : ∀ᶠ p in 𝓝 sample, bundle p := by
  unfold bundle
  simp only [Filter.eventually_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap0
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap1
  · apply special
    simpa only [blend0,zero_mul,one_mul] using gap2
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap3
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap4
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap5
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap6
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap7
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap8
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap9
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap10
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap11
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap12
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap13
  · apply ordinary
    simpa only [blend0,zero_mul,one_mul] using gap14
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap15
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap16
  · apply special
    simpa only [blend1,zero_mul,one_mul] using gap17
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap18
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap19
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap20
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap21
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap22
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap23
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap24
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap25
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap26
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap27
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap28
  · apply ordinary
    simpa only [blend1,zero_mul,one_mul] using gap29

#print axioms nearby
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
