import NetSlowCoreBoundaryWindowLowInputDirectedScale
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
variable {ε U c : ℝ}

set_option maxHeartbeats 1500000 in
theorem directed_collapse (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 < m) (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (slow : 8*SlowCore.speed k E R ≤ m)
    (small : 8*v 7 ≤ v 0) (hv : v ∈ S) (hu : u ∈ S) : u = v := by
  obtain ⟨z,hz,i,eq,bd⟩ := six_peak hs hp hu
  let M := |six (z-v) i|
  let c := sg (six (z-v) i)
  have mn : 0 ≤ M := abs_nonneg _
  have top (a) : c*six (z-v) a ≤ M := (AllCapture.under _ _).trans (bd z hz a)
  have bot (a) : -(c*six (z-v) a) ≤ M := by
    rw [← mul_neg]
    apply (AllCapture.under _ _).trans
    rw [abs_neg]
    exact bd z hz a
  have fl (w) (hw : w ∈ S) := pool_transfer hk hm.le hs hp tp (M := M)
    (fun y hy => bd y hy 3) (fun y hy => bd y hy 4) hw
  have fj : c*(k 7*(z-v) 5) ≤ SlowCore.speed k E R*M := by
    apply (AllCapture.under _ _).trans
    rw [abs_mul,abs_of_pos (hk 7)]
    exact (fl z hz).2
  have zero : M ≤ 0 := by
    by_contra! pos
    have less : SlowCore.speed k E R*M < m*M :=
      mul_lt_mul_of_pos_right (by linarith only [slow,speed_pos hk he hr]) pos
    have hi : i = 5 := by
      by_contra ne
      exact less.not_ge (six_inward_except hk hs hp hz i (fun h => (ne h).elim) c top bot
        (AllCapture.hit _) mn eq fj (mul_nonneg (speed_pos hk he hr).le mn))
    subst i
    have hit : c*(z 6-v 6) = M := AllCapture.hit _
    have side : -c = 1 ∨ -c = -1 := by unfold c sg; split <;> norm_num
    have sign : 0 ≤ -c*(z 7-v 7) := by
      have up := top 4
      simp [six] at up
      linarith only [hit,up]
    obtain ⟨d,dn,e,sm,low⟩ := directed_scale hk he hr hm hs hp hv hz small slow (M:=M) rfl
    have f (y) (hy : y ∈ S) : -c*(k 7*(y-v) 5) ≤ d*(m*E) := by
      rw [e,neg_mul,← mul_neg]
      apply (AllCapture.under _ _).trans
      rw [abs_neg,abs_mul,abs_of_pos (hk 7)]
      exact (fl y hy).2
    have r := adverse_bound hk hm hs hp hv side dn mn f (fun w hw => bd w hw 5)
      small sm low hz (by linarith only [hit]) sign
    simp [six,vel,velocity,envz_field] at eq
    simp only [Pi.sub_apply] at fj
    linarith only [congrArg (fun t => c*t) eq,fj,r,mul_nonneg (hk 9).le sign,
      congrArg (fun t => m*t) hit,less]
  have a (j) : six (u-v) j = 0 := abs_nonpos_iff.mp ((bd u hu j).trans zero)
  have h : (u-v) 7 = 0 := a 0
  have x : (u-v) 0+(u-v) 7 = 0 := a 1
  have l : (u-v) 0+(u-v) 7+(u-v) 1 = 0 := a 2
  have b : (u-v) 0+(u-v) 1+(u-v) 2+(u-v) 7 = 0 := a 3
  have y : (u-v) 6 = 0 := a 5
  have p := abs_nonpos_iff.mp ((fl u hu).1.trans zero)
  obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
  have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
    (by
      have a0 : (u-v) 0 = 0 := by linarith only [h,x]
      have a1 : (u-v) 1 = 0 := by linarith only [l,x]
      have a2 : (u-v) 2 = 0 := by linarith only [b,l]
      simp only [AllCapture.total,a0,a1,a2,p,y,h,abs_zero,add_zero,le_refl])
  ext j
  exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az j))

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_collapse
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
