import NetSlowCoreBoundaryRepairUniform
import NetSlowCoreBoundaryRepairRate
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}


def Valid (C : ℝ) (P : Op) (k : Nine.Rates) :=
  IsUnit P ∧ (∀ x, 0 ≤ slack C P k 1 x) ∧
  ∀ i, i ≠ 1 → ∀ x, x ≠ 0 → 0 < slack C P k i x

set_option maxHeartbeats 1300000 in
theorem near_valid (hc : C ∈ Icc 1 4) :
    ∀ᶠ k in 𝓝 (base C), Valid C (adjust C k) k := by
  filter_upwards [near_units hc,uniform_pos hc] with k hk pos
  refine ⟨hk.2,?_,fun i hi x nx => pos i x nx (fun e => (hi e).elim)⟩
  intro x
  rw [← invariance hc hk.1 x (-(x 13))]
  by_cases n : x + -(x 13) • axis = 0
  · rw [n]
    have z := slack_scale C (adjust C k) k 1 x 0
    rw [zero_smul,zero_pow (by norm_num : 2 ≠ 0),zero_mul] at z
    exact z.ge
  apply (pos _ _ n ?_).le
  intro _
  simp [Pi.smul_apply,show axis 13 = 1 by rfl]

theorem test {P : Op} (hc : C ∈ Icc 1 4) (h : Valid C P k) :
    priority_test (gauge C P) 1 (both (Binding.linear k)) := by
  intro u hu
  have n := minors_ne hu
  have pn : P (tr 0 (minors u)) ≠ 0 := by
    rw [tr0]
    intro e
    have q : (Ring.inverse P * P) (minors u) = 0 := by
      change Ring.inverse P (P (minors u)) = 0
      rw [e,map_zero]
    rw [Ring.inverse_mul_cancel _ h.1,one_eval] at q
    exact n q
  refine ⟨⟨0,ipos hc pn⟩,?_⟩
  intro i mx
  change ∀ j, energyQ C P j (minors u) ≤ energyQ C P i (minors u) at mx
  rw [rate P hc k hu]
  by_cases e : i = 1
  · subst i
    have l := h.2.1 (minors u)
    rw [slack,tax1] at l
    rcases (mx 0).lt_or_eq with a|a
    · left
      linarith only [a,l]
    exact Or.inr ⟨rfl,0,by norm_num,a⟩
  have t := tax_nonpos (fun j => energyQ C P j (minors u)) i mx
  have l := h.2.2 i e _ n
  rw [slack] at l
  left
  linarith only [t,l]

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.test
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
