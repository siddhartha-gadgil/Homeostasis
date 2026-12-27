import NetWhole
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

set_option maxHeartbeats 1800000 in
theorem cells (band : Band k n) (lb : 1/5 ≤ k 1) (lo : 32 ≤ n) (hi : n ≤ 65/2)
    (he : 0 < E) (ra : 35*E ≤ R) (rb : R ≤ 176/5*E)
    (assoc : 20 ≤ k 5*E) (hp : Growth.PositiveSteady k 1 E R p) :
    24/100*R ≤ V p ∧ V p ≤ 30/100*R ∧
    2/3*(k 8*E)*p 0 ≤ p 7 ∧ p 7 ≤ 6/5*(k 8*E)*p 0 := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,remove,output⟩ := budget band.toRegion hp
  have a := hp.1 0
  have z := hp.1 1
  have t := hp.1 2
  have d := hp.1 3
  have c := hp.1 5
  have y := hp.1 6
  have h := hp.1 7
  have ah : p 0+p 7 ≤ 21/100*p 1 := by
    linarith only [adp,mul_pos (band.pos 0) a,mul_le_mul_of_nonneg_right band.b z.le]
  have ha : 1/5*p 1 ≤ 11/10*(p 0+p 7) := by
    linarith only [adp,h,mul_le_mul_of_nonneg_right band.a a.le,
      mul_le_mul_of_nonneg_right lb z.le]
  have oh := mul_le_mul_of_nonneg_right band.cat h.le
  have ho := mul_pos (band.pos 10) h
  have tc : p 5 ≤ p 2 := by
    apply le_of_mul_le_mul_left _ (band.pos 4)
    linarith only [supply,d,mul_le_mul_of_nonneg_right band.fu c.le]
  have zt : 13/14*p 2 ≤ p 1 := by
    apply le_of_mul_le_mul_left _ (band.pos 2)
    linarith only [atp,mul_le_mul_of_nonneg_right band.cu t.le,
      mul_le_mul_of_nonneg_right band.fl t.le,mul_le_mul_of_nonneg_right lo t.le,
      mul_pos (band.pos 3) t,t]
  have nc := mul_le_mul_of_nonneg_right hi c.le
  have upper : V p ≤ 30/100*R := by
    unfold V
    linarith only [tc,zt,mass,ha,a,d,h,ra,c,nc,output,ho]
  have r : 23*E ≤ p 4 := by
    unfold V at upper
    linarith only [mass,reg,upper,ra,a,z,t,d,h,he]
  have pc : 460*p 3 ≤ 69/2*p 5 := by
    linarith only [transfer,mul_le_mul_of_nonneg_right assoc d.le,
      mul_le_mul_of_nonneg_left r (mul_pos (band.pos 5) d).le,nc,
      mul_le_mul_of_nonneg_right band.i c.le]
  have ct : 32*(p 2-p 5) ≤ p 5+p 3 := by
    linarith only [supply,mul_le_mul_of_nonneg_right band.fl t.le,
      mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr tc)]
  have tz : 32*p 1 ≤ 35*p 2 := by
    by_cases v : p 1 ≤ p 2
    · linarith only [v,t]
    linarith only [atp,mul_le_mul_of_nonneg_right band.cl z.le,
      mul_le_mul_of_nonneg_right band.d t.le,mul_le_mul_of_nonneg_right band.fu t.le,
      mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr (le_of_not_ge v))]
  have lower : 24/100*R ≤ V p := by
    unfold V
    linarith only [c,pc,ct,tz,mass,ah,a,rb,output,oh,mul_le_mul_of_nonneg_right lo c.le]
  have l : 8*E ≤ p 6 := by unfold V at lower; linarith
  have u : p 6 ≤ 54/5*E := by unfold V at upper; linarith
  have ka := (mul_pos (band.pos 8) a).le
  exact ⟨lower,upper,by linarith only [remove,mul_le_mul_of_nonneg_right band.rev h.le,mul_le_mul_of_nonneg_left l ka],
    by linarith only [remove,mul_le_mul_of_nonneg_right band.floor h.le,mul_pos (band.pos 9) h,mul_le_mul_of_nonneg_left u ka]⟩

end Wide
#print axioms Wide.cells
end
end GlobalEnvZ.Crossing.Net
