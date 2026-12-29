import NetSlowCoreSixGlobal
import NetSlowCoreBoundaryWindowLowInputGrowthFloor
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
variable {ε U c : ℝ}

theorem directed_coordinate (hc : c ≠ 0) (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (i : Fin 6) :
    ∃ z ∈ S, six (vel k m E R z v) i = 0 ∧
      ∀ w ∈ S, c*six (w-v) i ≤ c*six (z-v) i := by
  have cont : Continuous (fun w : Species => c*six (w-v) i) := by
    fin_cases i <;> simp [six,mobile] <;> fun_prop
  obtain ⟨z,hz,bd⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,?_,fun _ hw => bd hw⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => c*six (x t-v) i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx]
    exact bd (mem t)
  have a (l : Fin 8) := hasDerivAt_pi.mp ((dx 0).sub_const v) l
  have der (l : Fin 6) : HasDerivAt (fun t => six (x t-v) l)
      (six (velocity k m E R (x 0)) l) 0 := by
    fin_cases l
    · exact a 7
    · exact (a 0).add (a 7)
    · exact ((a 0).add (a 7)).add (a 1)
    · exact (((a 0).add (a 1)).add (a 2)).add (a 7)
    · exact (a 6).add (a 7)
    · exact a 6
  have e := loc.hasDerivAt_eq_zero ((der i).const_mul c)
  rw [hx] at e
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero]
  exact (mul_eq_zero.mp e).resolve_left hc

set_option maxHeartbeats 2000000 in
theorem signed_pools (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S) (hc : c ≠ 0)
    (fl : ∀ z ∈ S, c*(k 7*(z-v) 5) ≤ L) :
    ∃ q : Fin 6 → ℝ, (∀ z ∈ S, ∀ i, c*six (z-v) i ≤ q i) ∧
    (∃ z ∈ S, q 0 = c*(z 7-v 7) ∧
      (k 9+k 10+m)*q 0 = c*(k 8*(z 0*z 6-v 0*v 6))) ∧
    m*q 1+k 0*(q 1-q 0) ≤ k 1*(q 2-q 1) ∧
    m*q 2+k 2*(q 2-q 1) ≤ k 3*(q 3-q 2)+L ∧
    m*q 3+k 4*(q 3-q 2) ≤ L := by
  choose y hy eq bd using fun i => directed_coordinate hc hs hp hv i
  let q (i) := c*six (y i-v) i
  have top (i j) : c*six (y i-v) j ≤ q j := bd j _ (hy i)
  have flux (i) := fl _ (hy i)
  refine ⟨q,fun _ hz i => bd i _ hz,?_,?_,?_,?_⟩
  · refine ⟨y 0,hy 0,rfl,?_⟩
    have h := eq 0
    simp [six,vel,velocity,envz_field] at h
    simp [q,six]
    linarith only [congrArg (fun x => c*x) h]
  all_goals unfold q
  · have h := eq 1
    have e : m*six (y 1-v) 1 = k 0*(six (y 1-v) 0-six (y 1-v) 1)+
        k 1*(six (y 1-v) 2-six (y 1-v) 1) := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c*r) e
    linarith only [g,
      mul_le_mul_of_nonneg_left (top 1 0) (hk 0).le,
      mul_le_mul_of_nonneg_left (top 1 2) (hk 1).le]
  · have h := eq 2
    have e : m*six (y 2-v) 2 = k 2*(six (y 2-v) 1-six (y 2-v) 2)+
        k 3*(six (y 2-v) 3-six (y 2-v) 2)+k 7*(y 2-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c*r) e
    linarith only [g,flux 2,
      mul_le_mul_of_nonneg_left (top 2 1) (hk 2).le,
      mul_le_mul_of_nonneg_left (top 2 3) (hk 3).le]
  · have h := eq 3
    have e : m*six (y 3-v) 3 = k 4*(six (y 3-v) 2-six (y 3-v) 3)+k 7*(y 3-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c*r) e
    linarith only [g,flux 3,
      mul_le_mul_of_nonneg_left (top 3 2) (hk 4).le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_pools
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
