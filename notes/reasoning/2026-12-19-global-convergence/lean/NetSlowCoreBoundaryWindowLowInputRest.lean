import NetSlowCoreBoundaryWindowLowInputClock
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

structure Rest (k : Nine.Rates) (E R P T L M : ℝ) (S : Set Species) (v : Species) : Prop
    extends Clock k P T where
  core : Core k 0 E R S
  hp : Growth.PositiveSteady k 0 E R v
  hv : v ∈ S
  ln : 0 ≤ L
  mn : 0 ≤ M
  slow : 1000*T*L ≤ M
  flux : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L
  out : ∀ z ∈ S, |z 6-v 6| ≤ M

theorem Clock.bounds (w : Clock k P T) : P ≤ T ∧ 1/k 10 ≤ P/1000 := by
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  exact ⟨by linarith only [w.total,one_div_pos.mpr ip,one_div_pos.mpr (w.pos 4)],
    (div_le_iff₀ (w.pos 10)).mpr (by linarith only [w.exit])⟩

theorem rest_span (w : Rest k E R P T L M S v) (side : c = 1 ∨ c = -1) :
    ∃ z ∈ S, (k 9+k 10)*(c*(z 7-v 7)) = c*(k 8*(z 0*z 6-v 0*v 6)) ∧
      0 ≤ c*(z 7-v 7) ∧
      (∀ u ∈ S, c*(u 0-v 0)+c*(u 7-v 7) ≤ c*(z 7-v 7)+P*L) ∧
      ∀ u ∈ S, ∀ i : Fin 6, i ≤ 3 → c*six (u-v) i ≤ c*(z 7-v 7)+T*L := by
  have h (z) (hz : z ∈ S) : c*(k 7*(z-v) 5) ≤ L := by
    rcases side with rfl|rfl <;> linarith only [abs_le.mp (w.flux z hz)]
  obtain ⟨q,b,⟨z,hz,eq,e⟩,l,g,t⟩ := signed_pools w.pos w.core w.hp w.hv
    (show c ≠ 0 by rcases side with rfl|rfl <;> norm_num) h
  simp only [zero_mul,zero_add,add_zero] at l g t e
  have ft : k 4*(1/k 4) = 1 := mul_one_div_cancel (w.pos 4).ne'
  have a : q 3-q 2 ≤ (1/k 4)*L := by
    apply le_of_mul_le_mul_left _ (w.pos 4)
    linarith only [t,congrArg (fun x => x*L) ft]
  have d : q 2-q 1 ≤ (1/input k)*L := by
    apply le_of_mul_le_mul_left _ (w.pos 2)
    linarith only [g,mul_le_mul_of_nonneg_left a (w.pos 3).le,congrArg (fun x => x*L) w.atp]
  have f : q 1-q 0 ≤ P*L := by
    apply le_of_mul_le_mul_left _ (w.pos 0)
    linarith only [l,mul_le_mul_of_nonneg_left d (w.pos 1).le,congrArg (fun x => x*L) w.adp]
  refine ⟨z,hz,eq ▸ e,?_,?_,?_⟩
  · rw [← eq]
    simpa [six] using b v w.hv 0
  · intro u hu
    have x := b u hu 1
    simp [six] at x
    linarith only [eq,f,x]
  intro u hu i hi
  apply (b u hu i).trans
  have cases : ∀ j : Fin 6, j ≤ 3 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases i hi with rfl|rfl|rfl|rfl <;> linarith only [eq,a,d,f,congrArg (fun x => x*L) w.total,
    mul_nonneg (one_div_pos.mpr (w.pos 4)).le w.ln,mul_le_mul_of_nonneg_right w.bounds.1 w.ln,
    mul_nonneg w.pt.le w.ln]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_span
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
