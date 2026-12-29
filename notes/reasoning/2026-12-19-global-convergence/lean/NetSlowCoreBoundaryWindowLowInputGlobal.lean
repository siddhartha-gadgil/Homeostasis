import NetSlowCoreBoundaryWindowLowInputEquilibrium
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

variable {ε U : ℝ}

structure Limits (k : Nine.Rates) (E η ε U : ℝ) : Prop where
  one : η ≤ 1/100
  load : ratio k ≤ η
  exit : input k ≤ η*k 10
  gain : 1000*η*k 8*E ≤ k 9+k 10
  select : min (k 2) (k 4) ≤ η*(k 3+k 4)
  exchange : 100*η*k 1 ≤ k 0
  complex : input k+2*(k 5*U) ≤ η*k 7
  free : (input k+2*(k 5*U))*(k 6+k 7) ≤ η*k 5*(ε*E/2)*k 7
  slow : 2*input k ≤ k 1
  aa : 2*input k*k 0 ≤ η*k 1*k 10
  ff : 2*input k ≤ η*k 1
  pool : 4*input k*E ≤ k 7*U
  bind : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U

theorem global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (ep : 0 < η) (g : Gap k E R ε) (sel : 100*min (k 2) (k 4) ≤ ε*(k 3+k 4)) (l : Limits k E η ε U) :
    Cut.ClassGlobal k m E R := by
  have hy : Growth.Y k < R := by
    linarith only [g.room,mul_pos g.pos (Growth.Y_pos hk),mul_pos g.pos he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have d : Assumptions k m E R η S v :=
    ⟨hk,hm,he,ep,l.one,l.load,l.exit,c,st,⟨hp,tv⟩⟩
  have r : Budget k m E η η (k 5*U) S v := by
    refine ⟨output d l.slow l.aa l.ff,l.gain,l.exchange,?_,l.complex,?_⟩
    · exact fun z hz => mul_le_mul_of_nonneg_left (small_pool sel d g l.pool l.bind hz) (hk 5).le
    linarith only [l.free,mul_le_mul_of_nonneg_left (spare d g) (mul_pos (mul_pos ep (hk 5)) (hk 7)).le]
  exact (rigid d r le_rfl (Or.inl l.select) hx).trans (rigid d r le_rfl (Or.inl l.select) hu).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
