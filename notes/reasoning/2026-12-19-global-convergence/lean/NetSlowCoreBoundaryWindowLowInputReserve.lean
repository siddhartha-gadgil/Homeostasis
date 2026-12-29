import NetSlowCoreBoundaryWindowLowInputExcursion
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

theorem reserve (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (j : Joint k E R ε) (z : Species) (hz : z ∈ S)
    (top : ∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ z 3+(1-weight k ε)*z 5)
    (l : 100*z 5 ≤ 2*ε*E) : ε*E/2 ≤ z 4 := by
  obtain ⟨w,hw,b⟩ := test_floor d j hz
  have p := mul_pos j.pos d.he
  have cap (x) (hx : x ∈ S) : x 3+x 5 ≤ z 3+z 5+ε*E/10 := by
    have n := d.core.nonneg _ hx
    have te : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (d.core.totals _ hx) 0
    linarith only [top _ hx,mul_nonneg (weights d.hk g).1.le (d.core.nonneg _ hz 5),
      mul_le_mul_of_nonneg_right (weights d.hk g).2 (n 5),
      mul_le_mul_of_nonneg_left (show x 5 ≤ E by linarith only [te,n 0,n 1,n 2,n 3,n 7]) j.pos.le]
  have t := excursion d j hw hz cap
  have tau : τ k ≤ 1 := (div_le_one (add_pos (d.hk 3) (d.hk 4))).mpr (by linarith [d.hk 4])
  rcases le_total (w 2) (z 2) with low|high
  · linarith only [b,p,d.core.nonneg _ hz 3,mul_nonneg (sub_nonneg.mpr tau) (sub_nonneg.mpr low)]
  linarith only [b,p,l,t,mul_nonneg (Critical.coeff d.hk).2.1.le (sub_nonneg.mpr high)]

variable {σ : ℝ}

structure JointLimits (k : Nine.Rates) (E R η σ ε U : ℝ) : Prop where
  one : η ≤ 1/100
  load : ratio k ≤ η
  exit : input k ≤ η*k 10
  gain : 1000*η*k 8*E ≤ k 9+k 10
  weak : 20*k 8*(E+R) ≤ η*(k 9+k 10)
  exchange : 100*σ*k 1 ≤ η*k 0
  sp : 0 < σ
  sm : σ ≤ η/100
  complex : input k+2*(k 5*U) ≤ σ*k 7
  free : (input k+2*(k 5*U))*(k 6+k 7) ≤ σ*k 5*(ε*E/2)*k 7
  slow : 2*input k ≤ k 1
  aa : 2*input k*k 0 ≤ η*k 1*k 10
  ff : 2*input k ≤ η*k 1
  pool : 4*input k*E ≤ k 7*U
  bind : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U

theorem joint_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (ep : 0 < η) (g : Gap k E R ε) (j : Joint k E R ε) (l : JointLimits k E R η σ ε U) :
    Cut.ClassGlobal k m E R := by
  have hy : Growth.Y k < R := by
    linarith only [g.room,mul_pos g.pos (Growth.Y_pos hk),mul_pos g.pos he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have d : Assumptions k m E R η S v :=
    ⟨hk,hm,he,ep,l.one,l.load,l.exit,c,st,⟨hp,tv⟩⟩
  have r : Budget k m E η σ (k 5*U) S v := by
    refine ⟨output d l.slow l.aa l.ff,l.gain,by linarith only [l.exchange,mul_le_of_le_one_left (hk 0).le (show η ≤ 1 by linarith [l.one])],?_,l.complex,?_⟩
    · exact fun z hz => mul_le_mul_of_nonneg_left (pool_of_floor d g (reserve d g j) l.pool l.bind hz) (hk 5).le
    linarith only [l.free,mul_le_mul_of_nonneg_left (spare d g) (mul_pos (mul_pos l.sp (hk 5)) (hk 7)).le]
  exact (rigid d r (by linarith [l.sm]) (Or.inr ⟨l.weak,l.exchange,l.sm⟩) hx).trans (rigid d r (by linarith [l.sm]) (Or.inr ⟨l.weak,l.exchange,l.sm⟩) hu).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.joint_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
