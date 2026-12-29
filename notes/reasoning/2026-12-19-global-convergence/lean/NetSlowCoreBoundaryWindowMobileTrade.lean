import NetSlowCoreBoundaryWindowMobileFloor
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

theorem trade {X Q P g : ℝ} (xp : 0 < X) (qp : 0 < Q)
    (peak : 3*(X/10+4*Q)*P ≤ Q*X+(X/10+4*Q)*X/20)
    (floor : 9/20*X+4*Q ≤ g) : 180*P ≤ 23*(g-4/3*Q) := by
  have a : 3*P ≤ 17/100*X+Q := by
    apply le_of_mul_le_mul_left _ (show 0 < X/10+4*Q by positivity)
    linarith only [peak,sq_nonneg (X-35/2*Q),sq_nonneg Q]
  linarith only [a,floor,xp,qp]

set_option maxHeartbeats 1200000 in
theorem reduced_donor (d : Base k m E R q S v) (reg : regime k E R q) (hu : u ∈ S) :
    180*(k 5*u 3) ≤ 23*(k 5*v 4-4/3*(q+k 6*(q/k 7))) := by
  let Q := q+k 6*(q/k 7)
  let s := k 5*E/10+4*Q
  have p := mul_pos (d.hk 5) d.he
  have qp : 0 < Q := add_pos d.pq (mul_pos (d.hk 6) (div_pos d.pq (d.hk 7)))
  have ps : 0 < s := by unfold s; positivity
  have f := pool_bound d hu ps fun _ hz => core_floor d reg hz
  have e : k 7*Q = k 7*q+k 6*q := by
    unfold Q
    linarith only [congrArg (fun t => k 6*t) (mul_div_cancel₀ q (d.hk 7).ne')]
  apply trade p qp _ (ref_floor d reg)
  change 3*s*(k 5*u 3) ≤ Q*(k 5*E)+s*(k 5*E)/20
  apply le_of_mul_le_mul_left _ (d.hk 7)
  linarith only [mul_le_mul_of_nonneg_left f (d.hk 5).le,congrArg (fun t => t*(k 5*E)) e,
    mul_le_mul_of_nonneg_right d.kin.transfer (mul_pos ps p).le]

theorem trade_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : 10/9*Growth.Y k+E/2+4*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  have id : 4*k 4*(k 6+k 7)/(k 5*k 7) = 4*(k 4+k 6*(k 4/k 7))/k 5 := by
    have a := hk 5
    have b := hk 7
    field_simp
    ring
  rw [id] at hr
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  have h : Fast.Comparisons k (k 4) :=
    ⟨hk,by linarith [le_max_left (k 0) (k 4)],by linarith [le_max_right (k 0) (k 4)],atp,le_rfl,j,o⟩
  have qp := add_pos (hk 4) (mul_pos (hk 6) (div_pos (hk 4) (hk 7)))
  have hy : Growth.Y k < R := by
    linarith only [hr,he,Growth.Y_pos hk,div_pos (mul_pos (by norm_num : (0:ℝ) < 4) qp) (hk 5)]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have d := foundation h hm he c st (v := v) ⟨hp,tv⟩
  have reg : regime k E R (k 4) := hr
  have a := ref_floor d reg
  have p := mul_pos (hk 5) he
  have data : Data k m E R (k 4) S v := by
    refine ⟨d,Or.inr (Or.inr ⟨by linarith only [a,p,qp],fun _ hz => reduced_donor d reg hz⟩),?_⟩
    intro z hz
    apply le_of_mul_le_mul_left _ (hk 5)
    linarith only [reduced_donor d reg hz,a,p,qp]
  have fast : 39*(k 4+k 6*(k 4/k 7)) ≤ 20*(k 5*v 4) := by linarith only [a,p,qp]
  exact (quick data hx fast).trans (quick data hu fast).symm

theorem four_fifths (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : 4/5*E ≤ R) (hy : Growth.Y k ≤ 9/100*E)
    (eff : 20*k 4*(k 6+k 7) ≤ k 5*k 7*E)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  apply trade_global hk hm he _ adp atp cat
  have a : 4*k 4*(k 6+k 7)/(k 5*k 7) ≤ E/5 :=
    (div_le_iff₀ (mul_pos (hk 5) (hk 7))).mpr (by linarith only [eff])
  linarith only [a,hy,hr]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.trade_global
#print axioms Rim.Window.Mobile.four_fifths
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
