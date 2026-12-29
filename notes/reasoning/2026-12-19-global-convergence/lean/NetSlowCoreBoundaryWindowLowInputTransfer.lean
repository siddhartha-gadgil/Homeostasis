import NetSlowCoreBoundaryWindowLowInputAssociation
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

variable {σ : ℝ}

structure TransferLimits (k : Nine.Rates) (E R η σ ε U L : ℝ) : Prop where
  one : η ≤ 1/100
  load : ratio k ≤ η
  exit : input k ≤ η*k 10
  gain : Margin k η
  small : 20*U ≤ ε*E
  ul : U ≤ L
  cost : input k*E+2*k 6*U ≤ L*(ε*E/2)
  weak : min (k 2) (k 4) ≤ η*(k 3+k 4) ∨ 100*k 2 ≤ η*k 0 ∧ 100*k 2 ≤ η*k 10
  exchange : 100*σ*k 1 ≤ η*k 0
  sp : 0 < σ
  sm : σ ≤ η/100
  complex : input k+2*(min 1 (k 5)*L) ≤ σ*k 7
  free : (input k+2*(min 1 (k 5)*L))*(k 6+k 7) ≤ σ*k 5*(ε*E/2)*k 7
  slow : 2*input k ≤ k 1
  aa : 2*input k*k 0 ≤ η*k 1*k 10
  ff : 2*input k ≤ η*k 1
  pool : 4*input k*E ≤ k 7*U
  bind : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U

theorem transfer_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (ep : 0 < η) (g : Gap k E R ε) (j : Paths k E R ε) (l : TransferLimits k E R η σ ε U L) :
    Cut.ClassGlobal k m E R := by
  have hy : Growth.Y k < R := by
    linarith only [g.room,mul_pos g.pos (Growth.Y_pos hk),mul_pos g.pos he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have d : Assumptions k m E R η S v :=
    ⟨hk,hm,he,ep,l.one,l.load,l.exit,c,st,⟨hp,tv⟩⟩
  have r : Budget k m E η σ (min 1 (k 5)*L) S v := by
    refine ⟨output d l.slow l.aa l.ff,l.gain,by linarith only [l.exchange,mul_le_of_le_one_left (hk 0).le (show η ≤ 1 by linarith [l.one])],?_,l.complex,?_⟩
    · exact fun _ hz => association d g j (fun _ h => fast_pool d g j l.pool l.bind h) l.small l.ul l.cost hz
    linarith only [l.free,mul_le_mul_of_nonneg_left (spare d g) (mul_pos (mul_pos l.sp (hk 5)) (hk 7)).le]
  have close (u) (h : u ∈ S) : u = v := by
    rcases l.weak with sel|sel
    · exact rigid d r (by linarith [l.sm]) (Or.inl sel) h
    apply rigid_of d r (by linarith [l.sm]) _ h
    intro M H w basic _ _ z hz
    linarith only [offset_error d basic sel.1 sel.2 l.sm hz,
      mul_nonneg (Critical.coeff hk).2.1.le (abs_nonneg (z 2-v 2))]
  exact (close x hx).trans (close u hu).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.transfer_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
