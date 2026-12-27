import NetBudget
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

theorem ratio (band : Band k n) (ab : n*E ≤ R) (hp : Growth.PositiveSteady k 1 E R p) :
    k 5*p 3 ≤ 3/5 ∧ (8 ≤ n*(k 8*p 0) → k 5*R ≤ 2) := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,remove,output⟩ := budget band hp
  have a := hp.1 0
  have z := hp.1 1
  have t := hp.1 2
  have d := hp.1 3
  have c := hp.1 5
  have y := hp.1 6
  have h := hp.1 7
  have pn : 0 < n := by linarith [band.big]
  have ah : p 7 ≤ 21/100*p 1 := by
    linarith only [adp,a,mul_pos (band.pos 0) a,mul_le_mul_of_nonneg_right band.b z.le]
  have oh := mul_le_mul_of_nonneg_right band.cat h.le
  have ho := mul_pos (band.pos 10) h
  have tc : p 5 ≤ p 2 := by
    apply le_of_mul_le_mul_left _ (band.pos 4)
    linarith only [supply,d,mul_le_mul_of_nonneg_right band.fu c.le]
  have zt : 9/10*p 2 ≤ p 1 := by
    apply le_of_mul_le_mul_left _ (band.pos 2)
    linarith only [atp,mul_le_mul_of_nonneg_right band.cu t.le,
      mul_le_mul_of_nonneg_right band.fl t.le,mul_le_mul_of_nonneg_right band.big t.le,
      mul_pos (band.pos 3) t,t]
  have ce : 29/10*p 5 ≤ E := by linarith only [tc,zt,mass,a,d,h]
  have nc := mul_le_mul_of_nonneg_left ce pn.le
  have cc := mul_le_mul_of_nonneg_right band.big c.le
  have r : 5/8*R ≤ p 4 := by linarith only [nc,cc,c,reg,output,h,ab,ho]
  have tr : k 5*p 3*p 4 ≤ (n+2)*p 5 := by
    linarith only [transfer,mul_le_mul_of_nonneg_right band.i c.le]
  constructor
  · apply le_of_mul_le_mul_right _ (hp.1 4)
    linarith only [tr,r,ab,nc,cc,c]
  intro high
  have yy : 8*p 6 ≤ n*(12*p 7) := by
    linarith only [mul_le_mul_of_nonneg_right high y.le,congrArg (fun v => n*v) remove,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right band.rev h.le) pn.le]
  have yc : p 5 ≤ 2*p 7 := by
    apply le_of_mul_le_mul_left _ pn
    linarith only [output,yy,oh,mul_le_mul_of_nonneg_right band.big h.le,h]
  have zz : n*p 1 ≤ 11/10*((n+1)*p 5+p 3) := by
    linarith only [atp,supply,mul_le_mul_of_nonneg_right band.cl z.le,
      mul_le_mul_of_nonneg_right band.d t.le,mul_le_mul_of_nonneg_right band.fu t.le,
      mul_le_mul_of_nonneg_right band.fl t.le,mul_le_mul_of_nonneg_right band.big t.le]
  have mid : (n+2)*p 5 ≤ p 3 := by
    linarith only [zz,cc,c,mul_le_mul_of_nonneg_left yc pn.le,
      mul_le_mul_of_nonneg_left ah pn.le]
  apply le_of_mul_le_mul_right _ d
  linarith only [d,mid,tr,mul_le_mul_of_nonneg_left r (mul_pos (band.pos 5) d).le]

end Wide
#print axioms Wide.ratio
end
end GlobalEnvZ.Crossing.Net
