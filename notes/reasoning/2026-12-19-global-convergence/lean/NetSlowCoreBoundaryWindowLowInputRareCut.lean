import NetSlowCoreBoundaryWindowLowInputComparison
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

structure RareCut (r T σ δ η q : ℝ) : Prop where
  pσ : 0 < σ
  hσ0 : σ < 1/10000
  hσ1 : 100*σ*T < 1/100*r
  hσ2 : 4000*(2*σ)*(T+3*T) < r
  pδ : 0 < δ
  hδ0 : δ < 1/2
  hδ1 : δ*(1+T/r) < σ/4
  pη : 0 < η
  hη0 : 4*η < σ
  hη1 : 20*η < δ*σ
  pq : 0 < q
  hq0 : 200*q < σ*η*r
  hq1 : q < η*(r-3*q)
  hq2 : q*(T+q) < η*r
  hq3 : q < η/2*r
  hq4 : q < η*r
  hq5 : 2*q < r
  hq6 : 2*q*T < η/2*r*r
  hq7 : 2*q < η/2*r

theorem rare_cut (rp : 0 < r) (T : ℝ) :
    ∃ σ δ η q, RareCut r T σ δ η q := by
  have cσ : ∀ᶠ σ in 𝓝 (0:ℝ), σ < 1/10000 ∧
      100*σ*T < 1/100*r ∧ 4000*(2*σ)*(T+3*T) < r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simp [rp])
  obtain ⟨σ,pσ,hσ0,hσ1,hσ2⟩ := positive_choice cσ
  have cδ : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1/2 ∧
      δ*(1+T/r) < σ/4 := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by first | positivity | (simp; positivity))
  obtain ⟨δ,pδ,hδ0,hδ1⟩ := positive_choice cδ
  have cη : ∀ᶠ η in 𝓝 (0:ℝ), 4*η < σ ∧
      20*η < δ*σ := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by (simp; positivity))
  obtain ⟨η,pη,hη0,hη1⟩ := positive_choice cη
  have cq : ∀ᶠ q in 𝓝 (0:ℝ), 200*q < σ*η*r ∧
      q < η*(r-3*q) ∧
      q*(T+q) < η*r ∧
      q < η/2*r ∧
      q < η*r ∧
      2*q < r ∧
      2*q*T < η/2*r*r ∧
      2*q < η/2*r := by
    repeat' apply Filter.Eventually.and
    all_goals
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by first | positivity | (simp; positivity))
  obtain ⟨q,pq,hq0,hq1,hq2,hq3,hq4,hq5,hq6,hq7⟩ := positive_choice cq
  exact ⟨σ,δ,η,q,pσ,hσ0,hσ1,hσ2,pδ,hδ0,hδ1,pη,hη0,hη1,pq,hq0,hq1,hq2,hq3,hq4,hq5,hq6,hq7⟩

theorem rare_window (hk : ∀ i, 0 < k i) (rp : 0 < r) (z : RangeData k r R r T)
    (c : RareCut r T σ δ η q) (he : 0 < E) (et : E ≤ q) (low : input k ≤ q)
    (bind : k 5 ≤ q) (hm : 0 ≤ m) :
    Cut.ClassGlobal k m E R := by
  have e := c.pη
  have p := c.pσ
  have b := c.pq
  have h := c.pδ
  have tp := rp.trans_le (z.reg.1.trans z.reg.2)
  have hr := rp.trans_le z.reg.1
  have h0 := hk 0
  have h1 := hk 1
  have h5 := hk 5
  have h6 := hk 6
  have h9 := hk 9
  have h10 := hk 10
  have qi : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  have exit : input k ≤ η/2*k 10 := by
    linarith only [low,c.hq3,mul_le_mul_of_nonneg_left z.hydro.1 e.le]
  apply rare_global (σ:=σ) (δ:=δ) hk hm he hr (fun _ => by linarith [z.gap]) e _ exit
  refine ⟨⟨h,c.hδ0.le,?_,c.hη1,?_,?_⟩,p,c.hη0.le,c.hσ0.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply le_trans _ c.hδ1.le
    gcongr
    · exact z.back.2
    exact z.adp.1
  · linarith only [low,c.hq0,mul_le_mul_of_nonneg_left z.adp.1 (mul_pos p e).le]
  · linarith only [low,c.hq0,mul_le_mul_of_nonneg_left z.hydro.1 (mul_pos p e).le]
  · linarith only [c.hσ1,mul_le_mul_of_nonneg_left z.back.2 p.le,z.adp.1]
  · left
    linarith only [c.hq1,et,mul_le_mul_of_nonneg_left et e.le,mul_le_mul_of_nonneg_left z.gap e.le]
  · intro P pl _
    calc
      _ ≤ k 5*(R+E) := by gcongr
      _ ≤ q*(T+q) := by gcongr; exact z.reg.2
      _ ≤ η*r := c.hq2.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [z.transfer.1,h6,hm]) e.le
  · unfold Margin
    calc
      _ ≤ 4000*(2*σ)*(T+3*T) := by gcongr; exact z.release.2; exact z.hydro.2
      _ ≤ r := c.hσ2.le
      _ ≤ _ := le_min z.release.1 z.hydro.1
  · linarith only [low,c.hq4,mul_le_mul_of_nonneg_left z.adp.1 e.le]
  · linarith only [low,c.hq5,z.back.1]
  · calc
      _ ≤ 2*q*T := by gcongr; exact z.adp.2
      _ ≤ η/2*r*r := c.hq6.le
      _ ≤ _ := by gcongr; exact z.back.1; exact z.hydro.1
  linarith only [low,c.hq7,mul_le_mul_of_nonneg_left z.back.1 e.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rare_window
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
