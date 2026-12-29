import NetSlowCoreBoundaryWindowLowInputTransfer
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

variable {r T σ q : ℝ}

structure RangeData (k : Nine.Rates) (E R r T : ℝ) : Prop where
  sensor : E ∈ Icc r T
  reg : R ∈ Icc r T
  gap : Growth.Y k + r ≤ R
  adp : k 0 ∈ Icc r T
  back : k 1 ∈ Icc r T
  offRate : k 6 ≤ T
  transfer : k 7 ∈ Icc r T
  release : k 9 ∈ Icc r T
  hydro : k 10 ∈ Icc r T

structure Cutoffs (r T ε η σ L U s q : ℝ) : Prop where
  pε : 0 < ε
  hε0 : ε < 1
  hε1 : ε/9*T+ε*T < r
  hε2 : 2*ε*T < r
  pη : 0 < η
  hη0 : η < 1/100
  hη1 : 4000*η*(T+3*T) < r
  pσ : 0 < σ
  hσ0 : σ < η/100
  hσ1 : 100*σ*T < η*r
  pL : 0 < L
  hL0 : 2*L < σ*r
  hL1 : 2*L*(T+T) < σ*(ε*r/2)*r
  pU : 0 < U
  hU0 : 20*U < ε*r
  hU1 : U < L
  hU2 : 2*T*U < L*(ε*r/2)
  ps : 0 < s
  hs0 : 200*s < ε*r
  hs1 : 200*s*(T+T) < ε*r*r
  hs2 : 100*s < η*r
  pq : 0 < q
  hq0 : q/r < ε/100
  hq1 : q/r*T < ε^2*r/800
  hq2 : 100*q < ε*r
  hq3 : q/r < η
  hq4 : q < η*r
  hq5 : q+2*L < σ*r
  hq6 : (q+2*L)*(T+T) < σ*(ε*r/2)*r
  hq7 : q*T+2*T*U < L*(ε*r/2)
  hq8 : 2*q < r
  hq9 : 2*q*T < η*r*r
  hq10 : 2*q < η*r
  hq11 : 4*q*T < r*U
  hq12 : 40*q*(T+T) < ε^2*r*U
  hq13 : 20000*(q/r)*T < ε^2*r
  hq14 : 400000*(q/r)*T*(T+T) < ε^3*r*r
  hq15 : 20400*(q/r)*T < ε^2*r
  hq16 : q < s*min (ε/100) η

theorem cutoffs (rp : 0 < r) :
    ∃ ε η σ L U s q, Cutoffs r T ε η σ L U s q := by
  have cε : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1 ∧
      ε/9*T+ε*T < r ∧
      2*ε*T < r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simp [rp])
  obtain ⟨ε,pε,hε0,hε1,hε2⟩ := positive_choice cε
  have cη : ∀ᶠ η in 𝓝 (0:ℝ), η < 1/100 ∧
      4000*η*(T+3*T) < r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simp [rp])
  obtain ⟨η,pη,hη0,hη1⟩ := positive_choice cη
  have cσ : ∀ᶠ σ in 𝓝 (0:ℝ), σ < η/100 ∧
      100*σ*T < η*r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simp
            first | positivity)
  obtain ⟨σ,pσ,hσ0,hσ1⟩ := positive_choice cσ
  have cL : ∀ᶠ L in 𝓝 (0:ℝ), 2*L < σ*r ∧
      2*L*(T+T) < σ*(ε*r/2)*r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simp
            first | positivity)
  obtain ⟨L,pL,hL0,hL1⟩ := positive_choice cL
  have cU : ∀ᶠ U in 𝓝 (0:ℝ), 20*U < ε*r ∧
      U < L ∧
      2*T*U < L*(ε*r/2) := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by try simp
            first | positivity)
  obtain ⟨U,pU,hU0,hU1,hU2⟩ := positive_choice cU
  have cs : ∀ᶠ s in 𝓝 (0:ℝ), 200*s < ε*r ∧
      200*s*(T+T) < ε*r*r ∧
      100*s < η*r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simp
            first | positivity)
  obtain ⟨s,ps,hs0,hs1,hs2⟩ := positive_choice cs
  have cq : ∀ᶠ q in 𝓝 (0:ℝ), q/r < ε/100 ∧
      q/r*T < ε^2*r/800 ∧
      100*q < ε*r ∧
      q/r < η ∧
      q < η*r ∧
      q+2*L < σ*r ∧
      (q+2*L)*(T+T) < σ*(ε*r/2)*r ∧
      q*T+2*T*U < L*(ε*r/2) ∧
      2*q < r ∧
      2*q*T < η*r*r ∧
      2*q < η*r ∧
      4*q*T < r*U ∧
      40*q*(T+T) < ε^2*r*U ∧
      20000*(q/r)*T < ε^2*r ∧
      400000*(q/r)*T*(T+T) < ε^3*r*r ∧
      20400*(q/r)*T < ε^2*r ∧
      q < s*min (ε/100) η := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by try simp
            first | exact hL0 | exact hL1 | exact hU2 | positivity)
  obtain ⟨q,pq,hq0,hq1,hq2,hq3,hq4,hq5,hq6,hq7,hq8,hq9,hq10,hq11,hq12,hq13,hq14,hq15,hq16⟩ := positive_choice cq
  exact ⟨ε,η,σ,L,U,s,q,pε,hε0,hε1,hε2,pη,hη0,hη1,pσ,hσ0,hσ1,pL,hL0,hL1,pU,hU0,hU1,hU2,ps,hs0,hs1,hs2,pq,hq0,hq1,hq2,hq3,hq4,hq5,hq6,hq7,hq8,hq9,hq10,hq11,hq12,hq13,hq14,hq15,hq16⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.cutoffs
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
