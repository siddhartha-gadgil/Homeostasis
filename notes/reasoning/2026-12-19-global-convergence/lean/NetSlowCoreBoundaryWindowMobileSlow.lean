import NetSlowCoreBoundaryWindowMobileDrift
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

set_option maxHeartbeats 1600000 in
theorem direction (d : Data k m E R q S v) (b : Bounds S v (smallW ((q+m)/k 10)) M)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) (hu : u ∈ S) (i : Bool) (sg : ∀ t : ℝ, |s*t| = |t|)
    (hx : x ∈ S) (raw : 21*M ≤ s*row k i (u-v)+|adjust k (x-v)|)
    (top : (399/20-113/20*share k)*M ≤ s*row k i (u-v)) :
    0 < s*((u 0-v 0)+(u 7-v 7)) ∧ s*(if i then k 5*v 4*(u 3-v 3)+k 5*u 3*(u 4-v 4) else 0) ≤ 0 := by
  have scale {x y : ℝ} (h : |x| ≤ y) : -y ≤ s*x ∧ s*x ≤ y :=
    abs_le.mp ((sg _).le.trans h)
  have l := scale (delivered d b slow hu).2.le
  have a := scale (nucleotide d b slow hu).1.le
  have z := scale (atp d b slow hu).1.le
  have g := scale (b.small hu b.third.le)
  have t := congrFun (d.core.totals u hu) 0
  have e := congrFun d.ref.tv 0
  simp [envzCons] at t e
  constructor
  · by_contra! neg
    obtain ⟨ht,lt⟩ := tilt_bounds d
    have neg' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (show 0 ≤ 1-tilt k by linarith) (Critical.coeff d.hk).1.le) neg
    have tt := mul_le_mul_of_nonneg_left z.2 (sub_nonneg.mpr (share_bounds d).2)
    have j := mul_le_mul_of_nonneg_left g.1 ht.le
    simp [coord] at j
    have lower : (399/20-113/20*share k)*M - 29/10*M ≤
        s*(adjust k (u-v)-(u 3-v 3)-(u 5-v 5)) := by
      cases i <;> simp only [row,Pi.sub_apply,Bool.false_eq_true,↓reduceIte] at top <;>
        linarith only [l,top,b.pos]
    simp only [adjust,Pi.sub_apply,share] at lower tt
    linarith only [lower,a.2,tt,neg,neg',j,mul_le_mul_of_nonneg_right lt b.pos.le,b.pos,
      congrArg (fun x => s*x) t,congrArg (fun x => s*x) e]
  cases i
  · simp
  simp only [row,↓reduceIte,Pi.sub_apply,sub_zero] at raw
  simp only [↓reduceIte]
  have nn := d.core.nonneg _ hu
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  have ue : u 3 ≤ E := by linarith only [te,nn 0,nn 1,nn 2,nn 5,nn 7]
  have k1 := mul_pos (d.hk 5) (d.ref.hp.1 4)
  have k2 := mul_nonneg (d.hk 5).le (nn 3)
  simp [coord] at g
  rcases d.extra with big|tight
  · have p : 38/5*M ≤ s*(-(u 3-v 3)) := by
      linarith only [raw,scale (corrected d b slow hu).1,(corrected d b slow hx).1,
        mul_le_mul_of_nonneg_right (share_bounds d).2 b.pos.le]
    have y : s*(u 4-v 4) ≤ 512/5*M := by linarith only [g.2,p]
    have bp := mul_le_mul_of_nonneg_left (show 27/2*u 3 ≤ v 4 by linarith only [ue,big]) (d.hk 5).le
    linarith only [mul_le_mul_of_nonneg_left y k2,mul_le_mul_of_nonneg_left p k1.le,
      mul_le_mul_of_nonneg_right bp b.pos.le,mul_pos k1 b.pos]
  have p : 15*M ≤ s*(-(u 3-v 3)) := by
    linarith only [raw,scale ((corrected d b slow hu).2 tight),(corrected d b slow hx).2 tight,b.pos]
  have y : s*(u 4-v 4) ≤ 95*M := by linarith only [g.2,p]
  have bp := mul_le_mul_of_nonneg_left (show 13/2*u 3 ≤ v 4 by linarith only [ue,d.room]) (d.hk 5).le
  linarith only [mul_le_mul_of_nonneg_left y k2,mul_le_mul_of_nonneg_left p k1.le,
    mul_le_mul_of_nonneg_right bp b.pos.le,mul_pos k1 b.pos]

theorem row_decay (d : Data k m E R q S v) (b : Bounds S v (smallW ((q+m)/k 10)) M)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) (hu : u ∈ S) :
    |coord (u-v) 1| < 21*M := by
  obtain ⟨z,hz,i,e,mx⟩ := peak_row d.core hu v
  by_contra! bad
  have raw : 21*M ≤ |row k i (z-v)|+|adjust k (u-v)| := by
    have j := mx u hu false
    have l := abs_sub (row k false (u-v)) (adjust k (u-v))
    rw [show row k false (u-v)-adjust k (u-v) = coord (u-v) 1 by
      simp [row,coord]; ring] at l
    linarith only [bad,j,l]
  have low : (399/20-113/20*share k)*M ≤ |row k i (z-v)| := by
    linarith only [raw,(corrected d b slow hu).1]
  let s : ℝ := if 0 ≤ row k i (z-v) then 1 else -1
  have sg (t : ℝ) : |s*t| = |t| := by unfold s; split <;> simp
  have sign : s*row k i (z-v) = |row k i (z-v)| := by
    unfold s
    split
    · rename_i p; simp [abs_of_nonneg p]
    · rename_i p; simp [abs_of_neg (lt_of_not_ge p)]
  rw [← sign] at low raw
  obtain ⟨pa,loss⟩ := direction d b slow hz i sg hu raw low
  have n : s*(row k (!i) (z-v)-row k i (z-v)) ≤ 0 := by
    rw [mul_sub,sign]
    exact sub_nonpos.mpr ((le_abs_self _).trans ((sg _).le.trans (mx _ hz _)))
  have c : 0 < (if i then k 6 else k 7) := by split <;> apply d.hk
  have f := mul_nonpos_of_nonneg_of_nonpos c.le n
  have pt : 0 < 1-tilt k := by linarith [(tilt_bounds d).2]
  have j := mul_pos (mul_pos (mul_pos pt (Critical.coeff d.hk).1) (d.hk 0)) pa
  have l := mul_nonneg d.hm (show 0 ≤ s*row k i (z-v) by rw [sign]; exact abs_nonneg _)
  have r := congrArg (fun t => s*t) (drift d z i e)
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte] at r f loss <;>
    linarith only [f,l,j,r,loss]

theorem slow_rigid (d : Data k m E R q S v) (hx : x ∈ S) (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) :
    x = v := by
  by_contra ne
  obtain ⟨M,b,u,hu,i,top⟩ := witness d hx ne (Or.inl (rfl : (smallW ((q+m)/k 10)) = (smallW ((q+m)/k 10))))
  obtain ⟨n2,n3,n4⟩ := central d b hu (Or.inl rfl) top
  have t := top.1
  have a := row_decay d b slow hu
  fin_cases i <;> first | contradiction | norm_num [smallW] at t
  · have j : coord (u-v) 0 = coord (u-v) 1 + (u 5-v 5) := by simp [coord]
    rw [j] at t
    linarith only [a,t,(delivered d b slow hu).2,abs_add_le (coord (u-v) 1) (u 5-v 5)]
  · linarith only [a,t]
  change |u 2-v 2| = M*(113/20) at t
  linarith only [t,(atp d b slow hu).1]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.slow_rigid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
