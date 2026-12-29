import NetSlowCoreBoundaryWindowLowInputBridgeCost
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

theorem bridge_peak (w : Bridge k m E R M a b S v) (hu : u ∈ S)
    (high : mag5 (u-v) = M) :
    ∃ z ∈ S, ∃ c d : ℝ,
      (c = 1 ∨ c = -1) ∧ (d = 0 ∨ d = b) ∧
      coupledRead k a d (velocity k m E R z) = 0 ∧
      M/2 ≤ c*(coupledRead k a d z-coupledRead k a d v) ∧
      M/4 ≤ c*(z 6-v 6) ∧
      (d = 0 ∧ c*(z 5-v 5) ≤ 0 ∨ d = b ∧ 0 ≤ c*(z 5-v 5)) := by
  let f (d : ℝ) (z : Species) := coupledRead k a d z-coupledRead k a d v
  have peak (d : ℝ) : ∃ z ∈ S, coupledRead k a d (velocity k m E R z) = 0 ∧
      ∀ x ∈ S, |f d x| ≤ |f d z| := by
    have cont : Continuous (fun z => |f d z|) := by
      unfold f coupledRead
      have := continuous_W k
      fun_prop
    obtain ⟨x,hx,l⟩ := w.core.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
    obtain ⟨z,hz,e,t⟩ := coupledRead_peak w.core hx v a d
    exact ⟨z,hz,e,fun _ hy => (l hy).trans t⟩
  obtain ⟨x,hx,e,l⟩ := peak 0
  obtain ⟨y,hy,r,t⟩ := peak b
  have best : ∃ z ∈ S, ∃ d, (d = 0 ∨ d = b) ∧
      coupledRead k a d (velocity k m E R z) = 0 ∧
      (∀ p ∈ S, |f 0 p| ≤ |f d z|) ∧ ∀ p ∈ S, |f b p| ≤ |f d z| := by
    rcases le_total |f 0 x| |f b y| with h|h
    · exact ⟨y,hy,b,.inr rfl,r,fun _ hp => (l _ hp).trans h,t⟩
    exact ⟨x,hx,0,.inl rfl,e,l,fun _ hp => (t _ hp).trans h⟩
  obtain ⟨z,hz,d,alt,eq,g,h⟩ := best
  let c := sg (f d z)
  have side : c = 1 ∨ c = -1 := by unfold c sg; split <;> norm_num
  have hit : c*f d z = |f d z| := AllCapture.hit _
  have cost : |c*(b*(z 5-v 5))| ≤ M/4 := by
    rcases side with hc|hc <;> simpa [hc] using bridge_cost w hz
  have diff : c*f b z = c*f 0 z+c*(b*(z 5-v 5)) := by unfold f coupledRead; ring
  have up : 29*M/40 ≤ c*f d z := by
    have a := (bridge_error w hu).2
    change mag5 (u-v) ≤ |f 0 u|+11*M/40 at a
    linarith only [a,high,hit,g _ hu]
  have low : 19*M/40 ≤ c*f 0 z := by
    rcases alt with e|e <;> rw [e] at up <;> linarith only [up,diff,abs_le.mp cost,w.pos]
  have err := (bridge_error w hz).1
  change |f 0 z-(z 6-v 6)| ≤ M/10 at err
  refine ⟨z,hz,c,d,side,alt,eq,by change M/2 ≤ c*f d z; linarith only [up,w.pos],?_,?_⟩
  · rcases side with e|e <;> rw [e] at low ⊢ <;> linarith only [low,abs_le.mp err,w.pos]
  by_cases bp : 0 < b
  · rcases alt with rfl|rfl
    · left
      refine ⟨rfl,?_⟩
      apply le_of_mul_le_mul_left _ bp
      have q : c*f b z ≤ |f b z| := AllCapture.under _ _
      linarith only [diff,q,h z hz,hit]
    · right
      refine ⟨rfl,?_⟩
      apply le_of_mul_le_mul_left _ bp
      have q : c*f 0 z ≤ |f 0 z| := AllCapture.under _ _
      linarith only [diff,q,g z hz,hit]
  have eb := le_antisymm (le_of_not_gt bp) w.wb.1
  rcases le_total (c*(z 5-v 5)) 0 with j|j
  · exact .inl ⟨by rcases alt with e|e <;> linarith,j⟩
  exact .inr ⟨by rcases alt with e|e <;> linarith,j⟩
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
