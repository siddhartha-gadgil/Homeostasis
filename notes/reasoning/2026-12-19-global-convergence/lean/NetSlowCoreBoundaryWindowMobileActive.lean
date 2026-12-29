import NetSlowCoreBoundaryWindowMobileSelect
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

variable {δ A B C D V X G H Z : ℝ}

theorem active (f : Frame q M m δ A B C D V X G H Z)
    {L : ℝ} (floor : 3*M ≤ L) (donor : V+3*M ≤ L) (pool : X+19*M ≤ L)
    {l : ℝ} (hl : l ∈ ({0,δ,57/50} : Finset ℝ))
    (best : ∀ j ∈ ({0,δ,57/50} : Finset ℝ),
      j*H-|j-δ| * (2*M) ≤ l*H-|l-δ| * (2*M))
    (eq : rate δ A B C D V X G H Z m l = 0) : G+l*H ≤ L := by
  have a := best 0 (by simp)
  have b := best δ (by simp)
  have c := best (57/50) (by simp)
  have p : 0 < 57/50-δ := by linarith [f.cap]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl <;>
    simp only [zero_sub,abs_neg,abs_of_nonneg f.dp,sub_self,abs_zero,abs_of_pos p] at a b c
  · linarith only [bottom f floor donor (by linarith only [b]) eq,f.size]
  · have hi : H ≤ 2*M := by
      apply le_of_mul_le_mul_left _ p
      linarith only [c]
    linarith only [middle f floor donor pool (by linarith only [a]) hi eq,f.size]
  · apply top_tilt f floor donor pool _ eq
    apply le_of_mul_le_mul_left _ p
    linarith only [b]

theorem envelope {a b g n δ σ l : ℝ} (hz : u ∈ S)
    (best : ∀ j ∈ ({0,δ,57/50} : Finset ℝ), ∀ x ∈ S,
      score v a b g n δ M σ j x ≤ score v a b g n δ M σ l u) :
    ∀ j ∈ ({0,δ,57/50} : Finset ℝ),
      j*(σ*(u 7-v 7))-|j-δ| * (2*M) ≤ l*(σ*(u 7-v 7))-|l-δ| * (2*M) := by
  intro j hj
  have h := best j hj u hz
  unfold score form at h
  linarith only [h]
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.active
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
