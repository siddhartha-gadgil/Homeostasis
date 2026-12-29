import NetSlowCoreBoundaryWindowLowInputRangeLoad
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


theorem range_high_output (w : Excursion k m E R P T L S v) (he : 0 < E)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ph : 1 ≤ H) (bf : 1/k 10 ≤ P) (small : k 7*v 5+m*E ≤ 10*H*L)
    (hu : u ∈ S) (high : Growth.Y k ≤ u 6) : u 7 ≤ 22*(T+1/k 10)*H*L := by
  obtain ⟨z,hz,lim,eq⟩ := range_load w ph small hu
  have out := SlowCore.active w.pos he w.hm w.core hw z hz
  have n := w.core.nonneg z hz
  have mn : 0 ≤ mobile z := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
  have a : z 6-u 6 ≤ Cut.factor k*mobile z := by linarith only [out,high]
  have p := one_div_pos.mpr (w.pos 10)
  have t := add_pos (add_pos w.pt (delay_pos w.pos).1) p
  have be : β k ≤ 1 := (div_le_one (add_pos (w.pos 9) (w.pos 10))).mpr (by linarith [w.pos 9])
  have weight : (1/k 10)*Cut.factor k ≤ T+delayA k+1/k 10 := by
    unfold Cut.factor
    linarith only [mul_le_mul_of_nonneg_left be p.le,w.toResidence.exchange.2,
      mul_le_mul_of_nonneg_left bf (Critical.coeff w.pos).1.le,bf,w.toResidence.le]
  apply le_of_mul_le_mul_left _ t
  linarith only [eq,mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_left lim t.le,
    mul_le_mul_of_nonneg_right weight mn]

set_option maxHeartbeats 1800000 in
theorem range_small (w : Excursion k m E R P T L S v) (he : 0 < E)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ph : 1 ≤ H) (bf : 1/k 10 ≤ P) (time : 100*magnify k*T*m ≤ 1)
    (low : v 0 ≤ 8*H*(P*L)) (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    |six (u-v) i| ≤ 25*H*(T+1/k 10)*L := by
  obtain ⟨l,o⟩ := range_supply w.toResidence w.hp he w.hm bf time
  have small : k 7*v 5+m*E ≤ 10*H*L := by
    apply le_of_mul_le_mul_left _ w.pp
    linarith only [l,low]
  have hn := zero_le_one.trans ph
  have p := mul_le_mul_of_nonneg_left ph (mul_nonneg w.pt.le w.ln)
  have q := mul_le_mul_of_nonneg_right w.toResidence.le (mul_nonneg hn w.ln)
  have r := mul_nonneg (mul_nonneg hn (one_div_pos.mpr (w.pos 10)).le) w.ln
  have s := mul_nonneg w.pt.le w.ln
  have lim (c : ℝ) (side : c = 1 ∨ c = -1) : c*six (u-v) i ≤ 25*H*(T+1/k 10)*L := by
    obtain ⟨z,hz,e,n,a,g⟩ := excursion_span w side
    have b := g u hu i hi
    have nz := w.core.nonneg _ hz
    rcases side with rfl|rfl
    swap
    · linarith only [b,nz 7,o,mul_le_mul_of_nonneg_left small w.pp.le,q,p,r,s]
    rcases le_total (Growth.Y k) (z 6) with high|y
    · linarith only [b,w.hp.1 7,range_high_output w he hw ph bf small hz high,p,r,s]
    have d : z 0 ≤ 9*H*T*L := by
      linarith only [a z hz,low,q,mul_le_mul_of_nonneg_left ph (mul_nonneg w.pp.le w.ln)]
    have j := add_pos (w.pos 9) (w.pos 10)
    have ky : k 8*Growth.Y k ≤ k 9+k 10 := by
      apply le_of_mul_le_mul_right _ w.pp
      exact w.toResidence.target.le.trans (mul_le_mul_of_nonneg_left bf j.le)
    have t : z 7-v 7 ≤ 9*H*T*L := by
      apply le_of_mul_le_mul_left _ j
      linarith only [e,mul_nonneg w.hm n,
        mul_le_mul_of_nonneg_left y (mul_nonneg (w.pos 8).le (nz 0)),
        mul_le_mul_of_nonneg_right ky (nz 0),mul_le_mul_of_nonneg_left d j.le,
        mul_pos (mul_pos (w.pos 8) (w.hp.1 0)) (w.hp.1 6)]
    linarith only [t,b,p,r,s]
  rw [abs_le]
  constructor <;> linarith only [lim 1 (.inl rfl),lim (-1) (.inr rfl)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.range_small
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
