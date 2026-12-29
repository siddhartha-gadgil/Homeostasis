import NetSlowCoreBoundaryWindowLowInputRestGain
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

theorem rest_response (w : Rest k m E R P T L M S v) (big : 8*(P*L) ≤ v 0)
    (side : c = 1 ∨ c = -1) (bd : ∀ z ∈ S, |z 6-v 6| ≤ U) :
    ∃ H, 0 ≤ H ∧ (c = -1 → H ≤ v 7) ∧
      (k 9+k 10)*H ≤ k 8*v 6*(P*L)+2*k 8*v 0*U ∧
      (∀ u ∈ S, c*(u 0-v 0)+c*(u 7-v 7) ≤ H+P*L) ∧
      ∀ u ∈ S, ∀ i : Fin 6, i ≤ 3 → c*six (u-v) i ≤ H+T*L := by
  obtain ⟨z,hz,e,n,l,b⟩ := rest_span w side
  refine ⟨_,n,?_,?_,l,b⟩
  · intro hc
    rw [hc]
    linarith only [w.core.nonneg _ hz 7]
  have dn := mul_nonneg w.pp.le w.ln
  have g := directed_product (w.core.nonneg _ hz 6) (w.hp.1 0) dn (by linarith only [big,dn])
    side (show c*(z 0-v 0) ≤ P*L by linarith only [l z hz]) (bd z hz)
  linarith only [e,mul_nonneg w.hm n,mul_le_mul_of_nonneg_left g (w.pos 8).le]

set_option maxHeartbeats 1800000 in
theorem rest_large (w : Rest k m E R P T L M S v) (big : 8*(P*L) ≤ v 0)
    (side : c = 1 ∨ c = -1) (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    c*six (u-v) i ≤ 2*T*L := by
  obtain ⟨z,hz,s,sign,bd,j,f⟩ := rest_output w
  let U := -(s*(z 6-v 6))
  have un : 0 ≤ U := (abs_nonneg _).trans (bd z hz)
  obtain ⟨H,n,neg,g,l,_⟩ := rest_response w big sign bd
  have dn := mul_nonneg w.pp.le w.ln
  have a := And.intro w.occ w.gain
  have o := mul_le_mul_of_nonneg_right w.bounds.2 w.ln
  have d : 0 ≤ H+2*(P*L) := by linarith only [n,dn]
  have sm : s = -1 → 2*(H+2*(P*L)) ≤ v 0 := by
    intro e
    linarith only [a.1,neg e,big,w.hp.1 0]
  have r := adverse_product (w.core.nonneg _ hz 6) (w.hp.1 0) un d sign
    (show s*(z 0-v 0) ≤ H+2*(P*L) by linarith only [l z hz,j,o,dn]) sm (neg_neg _).symm
  have p := add_pos (w.pos 9) (w.pos 10)
  have low : k 8*v 0*U ≤ (k 9+k 10)*(P*L)/10 := by
    linarith only [f,g,mul_le_mul_of_nonneg_left r (w.pos 8).le,
      mul_le_mul_of_nonneg_right a.2 n,mul_le_mul_of_nonneg_right a.2 dn,
      mul_le_mul_of_nonneg_left o p.le,mul_nonneg p.le dn]
  obtain ⟨B,_,_,t,_,b⟩ := rest_response w big side bd
  have h : B ≤ P*L := by
    apply le_of_mul_le_mul_left _ p
    linarith only [low,t,mul_le_mul_of_nonneg_right a.2 dn,mul_nonneg p.le dn]
  linarith only [b u hu i hi,h,mul_le_mul_of_nonneg_right w.bounds.1 w.ln]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_large
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
