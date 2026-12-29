import NetSlowCoreBoundaryWindowMobilePeak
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

theorem central (d : Data k m E R q S v) (b : Bounds S v w M) (hu : u ∈ S)
    (tight : Narrow S v w M) (which : w = (smallW ((q+m)/k 10)) ∨ w = (largeW ((q+m)/k 10) (q/k 7))) {i : Fin 6} (top : Top k m E R v u w M i) :
    i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 := by
  have a := direct d b hu top
  have z := d.kin
  have p := mul_nonneg (d.hk 8).le (d.core.nonneg _ hu 0)
  have gap := div_pos (add_pos_of_pos_of_nonneg d.pq d.hm) (d.hk 10)
  have cancel : k 10*((q+m)/k 10) = q+m := mul_div_cancel₀ (q+m) (d.hk 10).ne'
  have yp := mul_pos (d.hk 8) (d.ref.hp.1 6)
  refine ⟨?_,?_,?_⟩ <;> intro hi <;> subst i
  · rcases le_total m (q/5) with low|high
    · linarith only [(controlled d b tight low hu).1,top.1,b.pos]
    rcases which with rfl|rfl <;> norm_num [cost,smallW,largeW] at a <;>
      linarith only [a,high,z.phos,d.pq,cancel]
  · rcases le_total m (q/5) with low|high
    · linarith only [(controlled d b tight low hu).2,top.1,b.pos,mul_le_mul_of_nonneg_left b.fourth b.pos.le]
    rcases which with rfl|rfl <;> norm_num [cost,smallW,largeW] at a <;>
      linarith only [a,high,z.phos,d.pq,p,d.out,mul_nonneg p gap.le,
        mul_nonneg d.hm gap.le,mul_pos (d.hk 9) gap,mul_pos yp gap,yp]
  have h := removal d b hu
  obtain ⟨t,e⟩ := top
  have f : (k 0+k 1+m)*coord (u-v) 4 =
      k 1*(coord (u-v) 1-coord (u-v) 5)+k 0*(u 7-v 7) := by
    have a := congrFun (d.core.totals u hu) 0
    have z := congrFun d.ref.tv 0
    have x := d.ref.hp.2 0
    have y := d.ref.hp.2 7
    simp [coord,velocity,envz_field,envzCons] at a z x y e ⊢
    linarith only [e,x,y,congrArg (fun t => k 1*t) a,congrArg (fun t => k 1*t) z]
  have p := d.hk 0
  have q := d.hk 1
  have l := (abs_sub _ _).trans (add_le_add (b.limits u hu 1) (b.limits u hu 5))
  have r := abs_add_le (k 1*(coord (u-v) 1-coord (u-v) 5)) (k 0*(u 7-v 7))
  rw [← f,abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (add_pos p q) d.hm),
    t,abs_mul,abs_of_pos q,abs_mul,abs_of_pos p] at r
  rcases which with rfl|rfl <;>
    norm_num [smallW,largeW] at r l <;>
    linarith only [r,mul_le_mul_of_nonneg_left h p.le,mul_le_mul_of_nonneg_left l q.le,
      mul_le_mul_of_nonneg_right z.adp b.pos.le,mul_nonneg d.hm b.pos.le,mul_pos p b.pos,mul_le_mul_of_nonneg_right z.release b.pos.le,mul_pos d.pq b.pos]

theorem quick (d : Data k m E R q S v) (hx : x ∈ S) (fast : 39*(q+k 6*(q/k 7)) ≤ 20*(k 5*v 4)) :
    x = v := by
  by_contra ne
  obtain ⟨M,b,u,hu,i,top⟩ := witness d hx ne (Or.inr (rfl : (largeW ((q+m)/k 10) (q/k 7)) = (largeW ((q+m)/k 10) (q/k 7))))
  obtain ⟨n2,n3,n4⟩ := central d b hu (Or.inl (by norm_num [largeW])) (Or.inr rfl) top
  have a := direct d b hu top
  have z := d.kin
  fin_cases i <;> first | contradiction | norm_num [cost,largeW] at a
  · have u3 := mul_nonneg (d.hk 5).le (d.core.nonneg _ hu 3)
    have v4 := mul_pos (d.hk 5) (d.ref.hp.1 4)
    have hi : q/k 7 ≤ 1/20 := (div_le_iff₀ (d.hk 7)).mpr (by linarith [z.transfer])
    have bound : 27/2*(k 5*u 3) ≤ q+k 6*(q/k 7)+k 5*v 4/20 ∨
        180*(k 5*u 3) ≤ 23*(k 5*v 4-4/3*(q+k 6*(q/k 7))) := by
      rcases d.reserve with big|fast'|quant|tight
      · exact Or.inl (donor_flux d hu big)
      · exact Or.inr (by linarith only [fast_donor d hu fast',d.pq,mul_pos (d.hk 6) (div_pos d.pq (d.hk 7))])
      · exact Or.inr (quant.2 u hu)
      exact Or.inr (by linarith only [mul_le_mul_of_nonneg_left (tight u hu) (d.hk 5).le,fast,v4])
    rcases bound with h|h <;> linarith only [a,fast,h,d.hm,z.phos,d.pq,
      mul_le_mul_of_nonneg_left hi d.hm,mul_le_mul_of_nonneg_left hi u3,
      mul_le_mul_of_nonneg_left hi v4.le,mul_pos (d.hk 6) (div_pos d.pq (d.hk 7))]
  · linarith only [a,d.hm,mul_div_cancel₀ q (d.hk 7).ne',z.phos,d.pq]
  linarith only [a,d.hm,z.select,d.hk 2]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.quick
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
