import NetCubeCont
import NetCubeGap0
import NetCubeGap1
import NetCubeGap2
import NetCubeGap3
import NetCubeGap4
import NetCubeGap5
import NetCubeGap6
import NetCubeGap7
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile
theorem neighborhood {l d i n m o r y b : ℝ}
    (h : margin l d i n m o (r*800) (y*800) b) :
    ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ augmented l d i n m o r y b p v := by
  apply tube _ (cont _ _ _ _ _ _ _ _ _) (hom _ _ _ _ _ _ _ _ _)
  intro v ne
  unfold augmented
  rw [show amount sample = 800 by norm_num [amount,sample]]
  apply lt_of_lt_of_le _ (h v)
  apply div_pos _ (by norm_num)
  by_contra! e
  apply ne
  ext i
  fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2),
    sq_nonneg (v 3),sq_nonneg (v 4),sq_nonneg (v 5)]

theorem ordinary {l d i n m o r y : ℝ}
    (h : margin l d i n m o (r*800) (y*800) 0) :
    ∀ᶠ p in 𝓝 sample, tested l d i n m o r y p := by
  filter_upwards [neighborhood h] with p hp
  intro v
  simpa only [augmented,zero_mul,add_zero] using hp v

theorem special {l d i n : ℝ} (h : margin l d i n 0 1 0 800 1) :
    ∀ᶠ p in 𝓝 sample, tested l d i n 0 1 0 1 p := by
  have pos : ∀ᶠ p in 𝓝 sample, ∀ i, 0 < p i := by
    apply eventually_all.mpr
    intro i
    have a : ContinuousAt (fun p : Species => p i) sample := (continuous_apply i).continuousAt
    exact a.eventually (lt_mem_nhds (show 0 < sample i by fin_cases i <;> norm_num [sample]))
  have a : margin l d i n 0 1 (0*800) (1*800) 1 := by simpa using h
  filter_upwards [neighborhood a,pos] with p hp pp
  unfold tested valid
  intro v
  simp only [augmented,zero_mul,one_mul] at hp ⊢
  exact quotient pp l d i n hp v

#print axioms special


set_option maxHeartbeats 5000000 in
theorem nearby : ∀ᶠ p in 𝓝 sample, box p := by
  unfold box
  apply (eventually_all_finite (by simp)).mpr
  intro l hl
  apply (eventually_all_finite (by simp)).mpr
  intro d hd
  apply (eventually_all_finite (by simp)).mpr
  intro i hi
  apply (eventually_all_finite (by simp)).mpr
  intro n hn
  simp only [Filter.eventually_and]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap0),
      ordinary (by simpa only [zero_mul,one_mul] using gap1),
      special gap2,
      ordinary (by simpa only [zero_mul,one_mul] using gap3),
      ordinary (by simpa only [zero_mul,one_mul] using gap4),
      ordinary (by simpa only [zero_mul,one_mul] using gap5)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap6),
      ordinary (by simpa only [zero_mul,one_mul] using gap7),
      special gap8,
      ordinary (by simpa only [zero_mul,one_mul] using gap9),
      ordinary (by simpa only [zero_mul,one_mul] using gap10),
      ordinary (by simpa only [zero_mul,one_mul] using gap11)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap12),
      ordinary (by simpa only [zero_mul,one_mul] using gap13),
      special gap14,
      ordinary (by simpa only [zero_mul,one_mul] using gap15),
      ordinary (by simpa only [zero_mul,one_mul] using gap16),
      ordinary (by simpa only [zero_mul,one_mul] using gap17)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap18),
      ordinary (by simpa only [zero_mul,one_mul] using gap19),
      special gap20,
      ordinary (by simpa only [zero_mul,one_mul] using gap21),
      ordinary (by simpa only [zero_mul,one_mul] using gap22),
      ordinary (by simpa only [zero_mul,one_mul] using gap23)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap24),
      ordinary (by simpa only [zero_mul,one_mul] using gap25),
      special gap26,
      ordinary (by simpa only [zero_mul,one_mul] using gap27),
      ordinary (by simpa only [zero_mul,one_mul] using gap28),
      ordinary (by simpa only [zero_mul,one_mul] using gap29)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap30),
      ordinary (by simpa only [zero_mul,one_mul] using gap31),
      special gap32,
      ordinary (by simpa only [zero_mul,one_mul] using gap33),
      ordinary (by simpa only [zero_mul,one_mul] using gap34),
      ordinary (by simpa only [zero_mul,one_mul] using gap35)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap36),
      ordinary (by simpa only [zero_mul,one_mul] using gap37),
      special gap38,
      ordinary (by simpa only [zero_mul,one_mul] using gap39),
      ordinary (by simpa only [zero_mul,one_mul] using gap40),
      ordinary (by simpa only [zero_mul,one_mul] using gap41)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap42),
      ordinary (by simpa only [zero_mul,one_mul] using gap43),
      special gap44,
      ordinary (by simpa only [zero_mul,one_mul] using gap45),
      ordinary (by simpa only [zero_mul,one_mul] using gap46),
      ordinary (by simpa only [zero_mul,one_mul] using gap47)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap48),
      ordinary (by simpa only [zero_mul,one_mul] using gap49),
      special gap50,
      ordinary (by simpa only [zero_mul,one_mul] using gap51),
      ordinary (by simpa only [zero_mul,one_mul] using gap52),
      ordinary (by simpa only [zero_mul,one_mul] using gap53)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap54),
      ordinary (by simpa only [zero_mul,one_mul] using gap55),
      special gap56,
      ordinary (by simpa only [zero_mul,one_mul] using gap57),
      ordinary (by simpa only [zero_mul,one_mul] using gap58),
      ordinary (by simpa only [zero_mul,one_mul] using gap59)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap60),
      ordinary (by simpa only [zero_mul,one_mul] using gap61),
      special gap62,
      ordinary (by simpa only [zero_mul,one_mul] using gap63),
      ordinary (by simpa only [zero_mul,one_mul] using gap64),
      ordinary (by simpa only [zero_mul,one_mul] using gap65)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap66),
      ordinary (by simpa only [zero_mul,one_mul] using gap67),
      special gap68,
      ordinary (by simpa only [zero_mul,one_mul] using gap69),
      ordinary (by simpa only [zero_mul,one_mul] using gap70),
      ordinary (by simpa only [zero_mul,one_mul] using gap71)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap72),
      ordinary (by simpa only [zero_mul,one_mul] using gap73),
      special gap74,
      ordinary (by simpa only [zero_mul,one_mul] using gap75),
      ordinary (by simpa only [zero_mul,one_mul] using gap76),
      ordinary (by simpa only [zero_mul,one_mul] using gap77)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap78),
      ordinary (by simpa only [zero_mul,one_mul] using gap79),
      special gap80,
      ordinary (by simpa only [zero_mul,one_mul] using gap81),
      ordinary (by simpa only [zero_mul,one_mul] using gap82),
      ordinary (by simpa only [zero_mul,one_mul] using gap83)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap84),
      ordinary (by simpa only [zero_mul,one_mul] using gap85),
      special gap86,
      ordinary (by simpa only [zero_mul,one_mul] using gap87),
      ordinary (by simpa only [zero_mul,one_mul] using gap88),
      ordinary (by simpa only [zero_mul,one_mul] using gap89)⟩
  · refine ⟨ordinary (by simpa only [zero_mul,one_mul] using gap90),
      ordinary (by simpa only [zero_mul,one_mul] using gap91),
      special gap92,
      ordinary (by simpa only [zero_mul,one_mul] using gap93),
      ordinary (by simpa only [zero_mul,one_mul] using gap94),
      ordinary (by simpa only [zero_mul,one_mul] using gap95)⟩

#print axioms nearby
end Cube
end
end GlobalEnvZ.Crossing.Net
