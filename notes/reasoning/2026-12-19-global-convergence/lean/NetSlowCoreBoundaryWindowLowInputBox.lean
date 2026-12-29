import NetSlowCoreBoundaryWindowLowInputRectangleGlobal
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

structure BoxCut (r T σ η q : ℝ) : Prop where
  sp : 0 < σ
  small : σ < 1/1000
  exchange : 200*σ*T < r
  ep : 0 < η
  gap : 20*η < σ
  floor : η*T < r
  room : 200*η*T < σ*(r/2)
  first : 52*η < σ^2
  second : 312*η*(T+T)^2 < σ^2*(r/2)*r
  qp : 0 < q
  bind : q*(T+T) < η*r
  clear : 20*q*T*(T+T) < η*r*r*r
  sel : q < η
  low : q < η*r
  cost : 4*q*T < r*r

theorem box_cut (rp : 0 < r) (T : ℝ) : ∃ σ η q, BoxCut r T σ η q := by
  have a : ∀ᶠ σ in 𝓝 (0:ℝ), σ < 1/1000 ∧ 200*σ*T < r := by
    apply Filter.Eventually.and
    · exact gt_mem_nhds (by norm_num)
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [rp])
  obtain ⟨σ,sp,l,j⟩ := positive_choice a
  have b : ∀ᶠ η in 𝓝 (0:ℝ), 20*η < σ ∧ η*T < r ∧ 200*η*T < σ*(r/2) ∧
      52*η < σ^2 ∧ 312*η*(T+T)^2 < σ^2*(r/2)*r := by
    repeat' apply Filter.Eventually.and
    all_goals exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; positivity)
  obtain ⟨η,ep,g,f,u,x,y⟩ := positive_choice b
  have c : ∀ᶠ q in 𝓝 (0:ℝ), q*(T+T) < η*r ∧ 20*q*T*(T+T) < η*r*r*r ∧
      q < η ∧ q < η*r ∧ 4*q*T < r*r := by
    repeat' apply Filter.Eventually.and
    all_goals exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by first | positivity | (simp; positivity))
  obtain ⟨q,qp,b₁,b₂,b₃,b₄,b₅⟩ := positive_choice c
  exact ⟨σ,η,q,sp,l,j,ep,g,f,u,x,y,qp,b₁,b₂,b₃,b₄,b₅⟩

theorem box_window (hk : ∀ i, 0 < k i) (rp : 0 < r) (z : RangeData k E R r T)
    (c : BoxCut r T σ η q) (y : r ≤ Growth.Y k) (low : input k ≤ q)
    (bind : k 5 ≤ q) (sel : min (k 2) (k 4)/(k 3+k 4) ≤ q)
    (hm : 0 ≤ m) : Cut.ClassGlobal k m E R := by
  have h0 := hk 0
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have he := rp.trans_le z.sensor.1
  have hr := rp.trans_le z.reg.1
  have tp := he.trans_le z.sensor.2
  have e := c.ep
  have b := c.qp
  have p := c.sp
  have qi : 0 < input k := div_pos (mul_pos (hk 2) h4) (add_pos h3 h4)
  apply rectangle_global (r:=r) (σ:=σ) hk hm he e
  refine ⟨rp,p,c.small.le,c.gap.le,z.gap,?_,?_,c.first,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [c.floor,y,mul_le_mul_of_nonneg_left z.sensor.2 e.le]
  · linarith only [c.room,mul_le_mul_of_nonneg_left z.sensor.2 e.le]
  · apply lt_of_le_of_lt _ (c.second.trans_le (mul_le_mul_of_nonneg_left z.sensor.1
      (show 0 ≤ σ^2*(r/2) by positivity)))
    gcongr
    · exact z.sensor.2
    exact z.reg.2
  · linarith only [c.exchange,mul_le_mul_of_nonneg_left z.back.2 p.le,z.adp.1]
  · calc
      _ ≤ q*(T+T) := by gcongr; exact z.reg.2; exact z.sensor.2
      _ ≤ η*r := c.bind.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [z.transfer.1]) e.le
  · have l : 20*input k*k 0*(E+R) ≤ η*k 1*k 10*Growth.Y k := by
      calc
        _ ≤ 20*q*T*(T+T) := by gcongr; exact z.adp.2; exact z.sensor.2; exact z.reg.2
        _ ≤ η*r*r*r := c.clear.le
        _ ≤ _ := by gcongr; exact z.back.1; exact z.hydro.1
    have h2 := hk 2
    unfold input Growth.Y envzACRValue at l
    field_simp at l
    linarith only [l]
  · exact (div_le_iff₀ (add_pos h3 h4)).mp (sel.trans c.sel.le)
  · exact low.trans (c.low.le.trans (mul_le_mul_of_nonneg_left z.adp.1 e.le))
  · exact low.trans (c.low.le.trans (mul_le_mul_of_nonneg_left z.back.1 e.le))
  · exact low.trans (c.low.le.trans (mul_le_mul_of_nonneg_left z.hydro.1 e.le))
  · exact (show 4*input k*E ≤ 4*q*T by gcongr; exact z.sensor.2).trans
      (c.cost.le.trans (mul_le_mul_of_nonneg_left z.transfer.1 rp.le))
  exact (show 4*input k*E ≤ 4*q*T by gcongr; exact z.sensor.2).trans
    (c.cost.le.trans (mul_le_mul_of_nonneg_left z.hydro.1 rp.le))

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.box_window
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
