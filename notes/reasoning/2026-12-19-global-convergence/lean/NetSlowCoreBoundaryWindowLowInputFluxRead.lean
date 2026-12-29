import NetSlowCoreBoundaryWindowLowInputBridgeStop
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

theorem clock_target (w : Clock k P T) : 1000*(k 8*Growth.Y k) ≤ k 9+k 10 := by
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
  linarith only [e,mul_le_mul_of_nonneg_left w.exit (mul_pos g (Growth.Y_pos hk)).le]


theorem Clock.exchange (w : Clock k P T) :
    Sensor.ratio k * k 1 = input k ∧ Sensor.ratio k * P = delayA k := by
  have d := add_pos (w.pos 3) (w.pos 4)
  have f := w.pos 1
  have a : Sensor.ratio k * k 1 = input k := by
    unfold Sensor.ratio input
    field_simp
  refine ⟨a,?_⟩
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) d
  apply mul_left_cancel₀ (w.pos 0).ne'
  unfold delayA
  rw [mul_left_comm,w.adp,← mul_assoc,a,mul_one_div_cancel ip.ne',mul_one_div_cancel (w.pos 0).ne']

theorem Clock.weight (w : Clock k P T) :
    500*((1/k 10)*Cut.factor k) ≤ T+delayA k+1/k 10 := by
  have be : β k ≤ 1 := (div_le_one (add_pos (w.pos 9) (w.pos 10))).mpr (by linarith [w.pos 9])
  have p := one_div_pos.mpr (w.pos 10)
  have r := (Critical.coeff w.pos).1
  unfold Cut.factor
  linarith only [w.bounds.1,w.bounds.2,p,mul_le_mul_of_nonneg_left be p.le,
    mul_le_mul_of_nonneg_left w.bounds.2 r.le,w.exchange.2,(delay_pos w.pos).1]

set_option maxHeartbeats 1700000 in
theorem full_flux_read (w : Rest k m E R P T L M S v) (he : 0 < E)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) (small : v 0 ≤ 8*(P*L))
    (hu : u ∈ S) (high : Growth.Y k ≤ u 6) : u 7 ≤ 18*T*L := by
  obtain ⟨z,hz,lim,eq⟩ := load_comparison w small hu
  have out := SlowCore.active w.pos he w.hm w.core hw z hz
  have n := w.core.nonneg z hz
  have mn : 0 ≤ mobile z := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
  have a : z 6-u 6 ≤ Cut.factor k*mobile z := by linarith only [out,high]
  have p := one_div_pos.mpr (w.pos 10)
  have t := add_pos (add_pos w.pt (delay_pos w.pos).1) p
  apply le_of_mul_le_mul_left _ t
  linarith only [eq,mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_left lim t.le,
    mul_le_mul_of_nonneg_right w.toClock.weight mn,mul_nonneg t.le (mul_nonneg w.pt.le w.ln)]

theorem flux_read (w : Rest k m E R P T L M S v) (he : 0 < E) (hm : 0 < m)
    (_fac : Cut.factor k ≤ 3) (small : v 0 ≤ 8*(P*L))
    (hu : u ∈ S) (high : Growth.Y k ≤ u 6) : u 7 ≤ 18*T*L := by
  exact full_flux_read w he (by intro e; exact (hm.ne' e).elim) small hu high
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.flux_read
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
