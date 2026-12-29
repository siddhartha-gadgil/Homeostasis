import NetSlowCoreBoundaryWindowLowInputMidpointSwing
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



set_option maxHeartbeats 1800000 in
theorem reserve_sensor (w : Midpoint k m E R P T L S v)
    (big : 4*(P+1/k 10)*L ≤ v 0) (occ : 10*v 7 ≤ v 0)
    (gain : 10*(k 8*v 6) ≤ k 9+k 10)
    (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    |six (u-v) i| ≤ 5*((T+1/k 10)*L) := by
  obtain ⟨z,hz,s,sign,bd,j,f⟩ := output_opposition w.pos w.hm w.core w.hp w.hv w.flux
  let U := -(s*(z 6-v 6))
  have un : 0 ≤ U := (abs_nonneg _).trans (bd z hz)
  obtain ⟨H,n,neg,g,l,_⟩ := reserve_swing w big sign bd
  have dn := mul_nonneg w.pp.le w.ln
  have o := mul_nonneg (one_div_pos.mpr (w.pos 10)).le w.ln
  have d : 0 ≤ H+(P+1/k 10)*L := by linarith only [n,dn,o]
  have sm : s = -1 → 2*(H+(P+1/k 10)*L) ≤ v 0 := by
    intro e
    linarith only [occ,neg e,big,w.hp.1 0]
  have r := adverse_product (w.core.nonneg _ hz 6) (w.hp.1 0) un d sign
    (show s*(z 0-v 0) ≤ H+(P+1/k 10)*L by linarith only [l z hz,j]) sm (neg_neg _).symm
  have p := add_pos (w.pos 9) (w.pos 10)
  have low : k 8*v 0*U ≤ 3*(k 9+k 10)*((P+1/k 10)*L) := by
    linarith only [f,g,mul_le_mul_of_nonneg_left r (w.pos 8).le,
      mul_le_mul_of_nonneg_right gain d,mul_le_mul_of_nonneg_right gain dn,
      mul_nonneg p.le dn,mul_nonneg p.le o]
  have bound (c : ℝ) (side : c = 1 ∨ c = -1) : c*six (u-v) i ≤ 5*((T+1/k 10)*L) := by
    obtain ⟨B,_,_,t,_,b⟩ := reserve_swing w big side bd
    have h : B ≤ 4*((P+1/k 10)*L) := by
      apply le_of_mul_le_mul_left _ p
      linarith only [low,t,mul_le_mul_of_nonneg_right gain dn,mul_nonneg p.le dn,mul_nonneg p.le o]
    linarith only [b u hu i hi,h,mul_le_mul_of_nonneg_right w.toResidence.le w.ln,o]
  rw [abs_le]
  constructor <;> linarith only [bound 1 (.inl rfl),bound (-1) (.inr rfl)]

set_option maxHeartbeats 2200000 in
theorem midpoint_sensor (w : Midpoint k m E R P T L S v)
    (he : 0 < E) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    |six (u-v) i| ≤ 5*((T+1/k 10)*L) := by
  rcases w.small with small|⟨big,occ,gain⟩
  swap
  · exact reserve_sensor w big occ gain hu i hi
  obtain ⟨z,hz,mx⟩ := w.core.compact.exists_isMaxOn ⟨v,w.hv⟩
    (show Continuous (fun z : Species => |z 6-v 6|) by fun_prop).continuousOn
  let U := |z 6-v 6|
  have bd (x) (hx : x ∈ S) : |x 6-v 6| ≤ U := mx hx
  let B := k 9+k 10
  have p : 0 < B := add_pos (w.pos 9) (w.pos 10)
  let r := (T+1/k 10)*L
  have rn : 0 ≤ r := mul_nonneg (add_pos w.pt (one_div_pos.mpr (w.pos 10))).le w.ln
  let d := r+k 8*(v 0+P*L)*U/B
  have eq : B*d = B*r+k 8*(v 0+P*L)*U := by unfold d; field_simp
  have b (x) (hx : x ∈ S) (j : Fin 6) (hj : j ≤ 3) : |six (x-v) j| ≤ d := by
    apply le_of_mul_le_mul_left _ p
    rw [eq]
    exact midpoint_swing w bd hx j hj
  have dn := (abs_nonneg _).trans (b u hu i hi)
  apply (b u hu i hi).trans
  change d ≤ 5*r
  rcases le_or_gt U (8*(magnify k*d)) with low|big
  · apply le_of_mul_le_mul_left _ p
    have q := mul_nonneg (w.pos 8).le (add_nonneg (w.hp.1 0).le (mul_nonneg w.pp.le w.ln))
    have a : 16*magnify k*k 8*(v 0+P*L) ≤ B := small
    linarith only [eq,mul_le_mul_of_nonneg_left low q,mul_le_mul_of_nonneg_right a dn,
      mul_nonneg p.le rn]
  rcases w.hm.eq_or_lt with e|hm
  · subst m
    have h := closed_reconstruct w.pos he w.core (hw rfl) w.hp (w.core.totals _ w.hv) b hz
    have t : U ≤ mag5 (z-v) := by
      unfold mag5 SlowCore.size
      change |(z-v) 6| ≤ _
      linarith only [abs_nonneg ((z-v) 0),abs_nonneg ((z-v) 1),abs_nonneg ((z-v) 2),
        abs_nonneg ((z-v) 7)]
    have g : 9+2*Cut.factor k ≤ 8*magnify k := by
      unfold magnify Cut.factor
      linarith only [(Critical.coeff w.pos).1,(Critical.coeff w.pos).2.2.1]
    linarith only [t,h,big,mul_le_mul_of_nonneg_right g dn]
  let c := sg (z 6-v 6)
  have side : c = 1 ∨ c = -1 := by unfold c sg; split <;> norm_num
  have hit : c*(z 6-v 6) = U := AllCapture.hit _
  obtain ⟨l,h⟩ := midpoint_peak w.pos hm w.core w.hp w.hv hz w.cap side hit big b w.flux
  have beta : β k*B = k 10 := div_mul_cancel₀ _ p.ne'
  have a : k 8*v 0*U ≤ 2*B*((1/k 10)*L) := by
    apply le_of_mul_le_mul_left _ (w.pos 10)
    linarith only [mul_le_mul_of_nonneg_right h p.le,congrArg (fun y => k 8*v 0*U*y) beta,
      congrArg (fun y => B*L*y) (mul_one_div_cancel (w.pos 10).ne')]
  have t : k 8*Growth.Y k*P = B*(1/k 10) := w.toResidence.target
  apply le_of_mul_le_mul_left _ p
  unfold r at eq ⊢
  linarith only [eq,a,mul_le_mul_of_nonneg_left l (mul_nonneg (mul_pos (w.pos 8) w.pp).le w.ln),
    congrArg (fun y => y*L) t,mul_nonneg (mul_pos p w.pt).le w.ln]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_sensor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
