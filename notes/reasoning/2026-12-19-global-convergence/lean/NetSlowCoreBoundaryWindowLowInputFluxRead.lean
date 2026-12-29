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

set_option maxHeartbeats 1700000 in
theorem flux_read (w : Rest k m E R P T L M S v) (he : 0 < E) (hm : 0 < m)
    (fac : Cut.factor k ≤ 3) (small : v 0 ≤ 8*(P*L))
    (hu : u ∈ S) (high : Growth.Y k ≤ u 6) : u 7 ≤ 18*T*L := by
  obtain ⟨z,hz,lim,eq⟩ := load_comparison w small hu
  have out := SlowCore.active w.pos he hm.le w.core (by intro e; exact (hm.ne' e).elim) z hz
  have n := w.core.nonneg z hz
  have mn : 0 ≤ mobile z := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
  have a : z 6-u 6 ≤ 53*T*L := by
    linarith only [out,high,mul_le_mul_of_nonneg_right fac mn,lim,mn]
  have p := one_div_pos.mpr (w.pos 10)
  have t := add_pos (add_pos w.pt (delay_pos w.pos).1) p
  have f : 1000*(1/k 10) ≤ T+delayA k+1/k 10 := by
    linarith only [w.bounds.1,w.bounds.2,(delay_pos w.pos).1,p]
  apply le_of_mul_le_mul_left _ t
  linarith only [eq,mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_left lim t.le,
    mul_le_mul_of_nonneg_right f (mul_nonneg w.pt.le w.ln),mul_nonneg p.le (mul_nonneg w.pt.le w.ln)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.flux_read
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
