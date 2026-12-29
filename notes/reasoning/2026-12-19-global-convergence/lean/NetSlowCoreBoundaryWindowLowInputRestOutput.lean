import NetSlowCoreBoundaryWindowLowInputRest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c T P : ℝ}

theorem output_opposition (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (fl : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L) :
    ∃ u ∈ S, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      (∀ z ∈ S, |z 6-v 6| ≤ -(c*(u 6-v 6))) ∧
      -(1/k 10)*L ≤ c*(u 7-v 7) ∧
      -((k 9+k 10)*((1/k 10)*L)) ≤ k 8*(c*(u 0*u 6-v 0*v 6)) := by
  obtain ⟨u,hu,e,b⟩ := six_coordinate hs hp hv 5
  let c := -sg (six (u-v) 5)
  have side : c = 1 ∨ c = -1 := by unfold c sg; split <;> norm_num
  have h : -(c*(u 6-v 6)) = |six (u-v) 5| := by
    unfold c
    rw [neg_mul,neg_neg]
    exact AllCapture.hit _
  have nz : -c ≠ 0 := by rcases side with hc|hc <;> rw [hc] <;> norm_num
  obtain ⟨z,hz,t,l⟩ := directed_coordinate nz hs hp hv 4
  have g : k 10*(z 7-v 7) = k 7*(z-v) 5-m*(z 6-v 6+ (z 7-v 7)) := by
    simp [six,vel,velocity,envz_field] at t
    simp only [Pi.sub_apply]
    linarith only [t]
  have f (x) (hx : x ∈ S) : -L ≤ c*(k 7*(x-v) 5) := by
    rcases side with hc|hc <;> rw [hc] <;> linarith only [abs_le.mp (fl x hx)]
  have up : 0 ≤ -(c*(z 6-v 6+(z 7-v 7))) := by
    have a := l v hv
    simp [six] at a
    linarith only [a]
  have a : -(1/k 10)*L ≤ c*(z 7-v 7) := by
    apply le_of_mul_le_mul_left _ (hk 10)
    linarith only [congrArg (fun x => c*x) g,f z hz,mul_nonneg hm up,
      congrArg (fun x => x*L) (mul_one_div_cancel (hk 10).ne')]
  have r : -(1/k 10)*L ≤ c*(u 7-v 7) := by
    have j := l u hu
    have m : -(c*(z 6-v 6)) ≤ -(c*(u 6-v 6)) := by
      rw [h]
      have b' : |z 6-v 6| ≤ |six (u-v) 5| := b z hz
      rcases side with hc|hc <;> rw [hc] <;> linarith only [abs_le.mp b']
    simp [six] at j
    linarith only [m,j,a]
  refine ⟨u,hu,c,side,fun _ hx => (b _ hx).trans h.ge,r,?_⟩
  have eq : k 8*(u 0*u 6-v 0*v 6) = k 7*(u-v) 5+k 9*(u 7-v 7)-m*(u 6-v 6) := by
    simp [six,vel,velocity,envz_field] at e
    simp only [Pi.sub_apply]
    linarith only [e]
  linarith only [congrArg (fun x => c*x) eq,f u hu,
    mul_nonneg hm (show 0 ≤ -(c*(u 6-v 6)) by rw [h]; exact abs_nonneg _),mul_le_mul_of_nonneg_left r (hk 9).le,
    congrArg (fun x => x*L) (mul_one_div_cancel (hk 10).ne')]

theorem rest_output (w : Rest k m E R P T L M S v) :
    ∃ u ∈ S, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      (∀ z ∈ S, |z 6-v 6| ≤ -(c*(u 6-v 6))) ∧
      -(1/k 10)*L ≤ c*(u 7-v 7) ∧
      -((k 9+k 10)*((1/k 10)*L)) ≤ k 8*(c*(u 0*u 6-v 0*v 6)) := by
  exact output_opposition w.pos w.hm w.core w.hp w.hv w.flux
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
