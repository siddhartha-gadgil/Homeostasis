import NetBudget
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

def exitRate (k : Nine.Rates) := k 6+k 7+1

theorem amount (band : Region k n) (ab : Supply k n E R) (hp : Growth.PositiveSteady k 1 E R p) :
    (n+1)*p 5 ≤ 3/8*R := by
  obtain ⟨mass,_,_,atp,supply,_,_,_⟩ := budget band hp
  have pn : 0 < n := by linarith [band.big]
  have a := hp.1 0
  have t := hp.1 2
  have d := hp.1 3
  have c := hp.1 5
  have h := hp.1 7
  have pc := band.pos 2
  have pf := band.pos 4
  have ct : 1/k 4*(n*p 5) ≤ p 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pf]
    linarith only [supply,c,d]
  have cz : (k 3+k 4)/(k 2*k 4)*(n*p 5) ≤ p 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have q := mul_le_mul_of_nonneg_left (show n*p 5 ≤ k 4*p 2 by linarith only [supply,c,d])
      (add_pos (band.pos 3) pf).le
    linarith only [q,congrArg (fun r => r*k 4) atp,mul_pos pf t]
  have e : cycle k*(n*p 5) ≤ E := by
    rw [cycle,band.j]
    linarith only [ct,cz,mass,congrArg (fun v => v*p 5) (one_div_mul_cancel pn.ne'),a,d,h]
  apply le_of_mul_le_mul_left _ (time_pos band)
  unfold Supply at ab
  linarith only [ab,mul_le_mul_of_nonneg_left e (show 0 ≤ 1+1/n by positivity),
    congrArg (fun v => v*(cycle k*p 5)) (one_div_mul_cancel pn.ne')]

theorem ratio (band : Region k n) (ab : Supply k n E R) (hp : Growth.PositiveSteady k 1 E R p) :
    n*(k 5*p 3) ≤ 3/5*exitRate k ∧ (8 ≤ n*(k 8*p 0) → n*(k 5*R) ≤ 2*exitRate k) := by
  obtain ⟨mass,reg,adp,atp,supply,transfer,remove,output⟩ := budget band hp
  have a := hp.1 0
  have z := hp.1 1
  have t := hp.1 2
  have d := hp.1 3
  have c := hp.1 5
  have h := hp.1 7
  have pn : 0 < n := by linarith [band.big]
  have ah : p 7 ≤ 21/100*p 1 := by
    linarith only [adp,a,mul_pos (band.pos 0) a,mul_le_mul_of_nonneg_right band.b z.le]
  have oh := mul_le_mul_of_nonneg_right band.cat h.le
  have ho := mul_pos (band.pos 10) h
  have nc := amount band ab hp
  have r : 5/8*R ≤ p 4 := by linarith only [nc,reg,output,h,ho]
  have pe : 0 < exitRate k := by unfold exitRate; have := band.pos 6; have := band.pos 7; positivity
  rw [← band.j] at transfer
  change k 5*p 3*p 4 = exitRate k*p 5 at transfer
  constructor
  · apply le_of_mul_le_mul_right _ (hp.1 4)
    linarith only [congrArg (fun v => n*v) transfer,
      mul_le_mul_of_nonneg_left (show n*p 5 ≤ 3/5*p 4 by linarith only [nc,c,r]) pe.le]
  intro high
  have yy : 8*p 6 ≤ n*(12*p 7) := by
    linarith only [mul_le_mul_of_nonneg_right high (hp.1 6).le,congrArg (fun v => n*v) remove,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right band.rev h.le) pn.le]
  have yc : p 5 ≤ 2*p 7 := by
    apply le_of_mul_le_mul_left _ pn
    linarith only [output,yy,oh,mul_le_mul_of_nonneg_right band.big h.le,h]
  have zz : n*p 1 ≤ 6/5*((n+1)*p 5+p 3) := by
    apply le_of_mul_le_mul_left _ (band.pos 2)
    have f := band.fl
    have l := mul_le_mul_of_nonneg_left band.release pn.le
    have m := mul_le_mul_of_nonneg_left f (band.pos 2).le
    have j := mul_le_mul_of_nonneg_right band.cl (band.pos 4).le
    have u : n*(k 3+k 4+1) ≤ 6/5*(k 2*k 4) := by
      linarith only [l,m,j,mul_le_mul_of_nonneg_left band.big pn.le,
        mul_le_mul_of_nonneg_left band.cl pn.le]
    linarith only [mul_le_mul_of_nonneg_right u t.le,congrArg (fun v => n*v) atp,
      congrArg (fun v => k 2*v) supply]
  have mid : n*p 5 ≤ 5/4*p 3 := by
    linarith only [zz,mul_le_mul_of_nonneg_right band.big c.le,c,
      mul_le_mul_of_nonneg_left yc pn.le,mul_le_mul_of_nonneg_left ah pn.le]
  apply le_of_mul_le_mul_right _ d
  linarith only [mul_le_mul_of_nonneg_left r (mul_pos pn (mul_pos (band.pos 5) d)).le,
    congrArg (fun v => n*v) transfer,mul_le_mul_of_nonneg_left mid pe.le]

end Wide
#print axioms Wide.ratio
end
end GlobalEnvZ.Crossing.Net
