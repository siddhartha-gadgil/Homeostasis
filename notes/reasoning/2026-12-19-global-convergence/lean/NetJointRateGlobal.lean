import NetJointRateSensitivity
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

def Safe (c : ℝ) :=
    ∀ (s L B : ℝ), 0 < s → 1 ≤ L → 10 ≤ B →
    ∀ (k : Nine.Rates) (m E R : ℝ), Growth.PositiveSteady k m E R (ref s L B) →
    ∀ (k' : Nine.Rates) (m' E' R' : ℝ),
    (∀ j, Within c (k j) (k' j)) → Within c m m' → Within c E' E → Within c R' R →
    Robust.good (k',m',E',R')

theorem uniform : ∃ c : ℝ, 1 < c ∧ Safe c := by
  obtain ⟨δ,pd,cone⟩ := Partition.cone
  let t := min (1/1000) (δ/400000)
  have pt : 0 < t := by unfold t; positivity
  have le : t ≤ 1/1000 := min_le_left _ _
  have d : 18100*(17*t) < δ := by linarith [show t ≤ δ/400000 from min_le_right _ _]
  have cont : ContinuousAt (fun x : ℝ => x^14) 1 := by fun_prop
  have ne : ∀ᶠ c : ℝ in 𝓝[>] (1:ℝ), c^14 < 1+t :=
    (cont.eventually (gt_mem_nhds (show (1:ℝ)^14 < 1+t by simpa using pt))).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,small,hc⟩ := (ne.and self_mem_nhdsWithin).exists
  change 1 < c at hc
  refine ⟨c,hc,?_⟩
  intro s L B hs hl hb k m E R hp k' m' E' R' hk hm he hr
  have pk := fun j => (hk j).right
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists pk hm.right he.left hr.left
  let v : Species := delta (ref s L B) x
  have z : dist (shape L v) sample < δ :=
    lt_of_le_of_lt (distance hl (by positivity : 0 ≤ 17*t)
      (JointRate.sensitivity hs hl hb hp hc.le pt.le le small.le hk hm he hr hx)) d
  have pos : 0 < 1+v 3 := by
    apply pos_of_mul_pos_right _ (hp.1 3).le
    rw [show ref s L B 3*(1+v 3) = x 3 from recover hp.1 x 3]
    exact hx.1 3
  have more : shape L v 3 ≤ B*(1+v 3) := mul_le_mul_of_nonneg_right hb pos.le
  apply cone _ z s L _ hs hl more k' m' E' R' pk hm.right he.left hr.left
  rw [show s • Partition.stretch (shape L v) L (B*(1+v 3)) = x from identify hl hp.1 x]
  exact hx

#print axioms uniform
end JointRate
end
end GlobalEnvZ.Crossing.Net
