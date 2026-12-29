import NetSlowCoreBoundaryWindowLowInputReserveCapacity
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


theorem range_output (w : Excursion k m E R P T L S v) (side : c = 1 ∨ c = -1) :
    ∃ u ∈ S, (∀ z ∈ S, c*(u 6-v 6) ≤ c*(z 6-v 6)) ∧
      -(1/k 10)*L ≤ c*(u 7-v 7) ∧
      -((k 9+k 10+m)*((1/k 10)*L)) ≤ k 8*(c*(u 0*u 6-v 0*v 6)) := by
  have hk := w.pos
  have hm := w.hm
  have hs := w.core
  have hp := w.hp
  have hv := w.hv
  have fl := w.flux
  have nz : -c ≠ 0 := by rcases side with hc|hc <;> rw [hc] <;> norm_num
  obtain ⟨u,hu,e,b⟩ := directed_coordinate nz hs hp hv 5
  have cmp (x) (hx : x ∈ S) : c*(u 6-v 6) ≤ c*(x 6-v 6) := by
    have t := b x hx
    simp [six] at t
    linarith only [t]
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
      linarith only [cmp z hz]
    simp [six] at j
    linarith only [m,j,a]
  refine ⟨u,hu,cmp,r,?_⟩
  have eq : k 8*(u 0*u 6-v 0*v 6) = k 7*(u-v) 5+k 9*(u 7-v 7)-m*(u 6-v 6) := by
    simp [six,vel,velocity,envz_field] at e
    simp only [Pi.sub_apply]
    linarith only [e]
  linarith only [congrArg (fun x => c*x) eq,f u hu,
    mul_nonneg hm (mul_nonneg (one_div_pos.mpr (hk 10)).le w.ln),
    mul_nonneg hm (show 0 ≤ -(c*(u 6-v 6)) by linarith only [cmp v hv]),mul_le_mul_of_nonneg_left r (hk 9).le,
    congrArg (fun x => x*L) (mul_one_div_cancel (hk 10).ne')]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
