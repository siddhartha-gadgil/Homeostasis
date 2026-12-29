import NetSlowCoreBoundaryWindowLowInputMidpointSpan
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


theorem Residence.target (w : Residence k P T) : k 8*Growth.Y k*P = (k 9+k 10)*(1/k 10) := by
  have hk := w.pos
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have g := hk 8
  have j := hk 10
  have e : k 8*Growth.Y k*(k 10*P) = k 9+k 10 := by
    have t : P = holdTime k := by
      apply mul_left_cancel₀ a.ne'
      rw [w.adp]
      have i : 0 < input k := div_pos (mul_pos c f) (add_pos d f)
      unfold holdTime
      field_simp
    rw [t]
    unfold Growth.Y envzACRValue holdTime input
    field_simp
  field_simp
  linarith only [e]

set_option maxHeartbeats 1600000 in
theorem midpoint_swing (w : Midpoint k m E R P T L S v)
    (bd : ∀ z ∈ S, |z 6-v 6| ≤ U) (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    (k 9+k 10)*|six (u-v) i| ≤ (k 9+k 10)*((T+1/k 10)*L)+k 8*(v 0+P*L)*U := by
  have p := add_pos (w.pos 9) (w.pos 10)
  have lim (c : ℝ) (side : c = 1 ∨ c = -1) :
      (k 9+k 10)*(c*six (u-v) i) ≤ (k 9+k 10)*((T+1/k 10)*L)+k 8*(v 0+P*L)*U := by
    obtain ⟨z,hz,e,n,t,h⟩ := midpoint_span w side
    have a : c*(z 0-v 0) ≤ P*L := by linarith only [t z hz]
    have y : z 6 ≤ Growth.Y k+U := by linarith only [abs_le.mp (bd z hz),w.cap]
    have b : c*(z 6-v 6) ≤ U := by
      rcases side with rfl|rfl <;> linarith only [abs_le.mp (bd z hz)]
    have g : c*(z 0*z 6-v 0*v 6) ≤ (Growth.Y k+U)*(P*L)+v 0*U := by
      linarith only [mul_le_mul_of_nonneg_left a (w.core.nonneg _ hz 6),
        mul_le_mul_of_nonneg_right y (mul_nonneg w.pp.le w.ln),mul_le_mul_of_nonneg_left b (w.hp.1 0).le]
    linarith only [mul_le_mul_of_nonneg_left g (w.pos 8).le,e,mul_nonneg w.hm n,
      mul_le_mul_of_nonneg_left (h u hu i hi) p.le,congrArg (fun r => r*L) w.toResidence.target]
  rcases le_total 0 (six (u-v) i) with a|a
  · rw [abs_of_nonneg a]
    linarith only [lim 1 (.inl rfl)]
  rw [abs_of_nonpos a]
  linarith only [lim (-1) (.inr rfl)]

theorem reserve_swing (w : Midpoint k m E R P T L S v) (big : 4*(P+1/k 10)*L ≤ v 0)
    (side : c = 1 ∨ c = -1) (bd : ∀ z ∈ S, |z 6-v 6| ≤ U) :
    ∃ H, 0 ≤ H ∧ (c = -1 → H ≤ v 7) ∧
      (k 9+k 10)*H ≤ k 8*v 6*(P*L)+5/4*k 8*v 0*U ∧
      (∀ u ∈ S, c*(u 0-v 0)+c*(u 7-v 7) ≤ H+P*L) ∧
      ∀ u ∈ S, ∀ i : Fin 6, i ≤ 3 → c*six (u-v) i ≤ H+T*L := by
  obtain ⟨z,hz,e,n,t,h⟩ := midpoint_span w side
  refine ⟨_,n,?_,?_,t,h⟩
  · intro hc
    rw [hc]
    linarith only [w.core.nonneg _ hz 7]
  have a : c*(z 0-v 0) ≤ P*L := by linarith only [t z hz]
  have y : z 6 ≤ v 6+U := by linarith only [abs_le.mp (bd z hz)]
  have b : c*(z 6-v 6) ≤ U := by
    rcases side with rfl|rfl <;> linarith only [abs_le.mp (bd z hz)]
  have g : c*(z 0*z 6-v 0*v 6) ≤ (v 6+U)*(P*L)+v 0*U := by
    linarith only [mul_le_mul_of_nonneg_left a (w.core.nonneg _ hz 6),
      mul_le_mul_of_nonneg_right y (mul_nonneg w.pp.le w.ln),mul_le_mul_of_nonneg_left b (w.hp.1 0).le]
  have d : 4*(P*L) ≤ v 0 := by
    linarith only [big,mul_nonneg (one_div_pos.mpr (w.pos 10)).le w.ln]
  have un := (abs_nonneg _).trans (bd z hz)
  linarith only [mul_le_mul_of_nonneg_left g (w.pos 8).le,e,mul_nonneg w.hm n,
    mul_le_mul_of_nonneg_right d (mul_nonneg (w.pos 8).le un)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_swing
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
