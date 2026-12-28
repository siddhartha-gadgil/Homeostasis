import NetSlowCoreSixInward
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


set_option maxHeartbeats 1500000 in
theorem six_collapse (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (slow : speed k E R < m)
    (low : ∀ u ∈ S, u 6 ≤ v 0) (hu : u ∈ S) : u = v := by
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
  have fl (w) (hw : w ∈ S) := pool_transfer hk hm hs hp tp (M := M)
    (fun y hy => bd y hy 3) (fun y hy => bd y hy 4) hw
  have fj : c*(k 7*(z-v) 5) ≤ speed k E R*M := by
    apply (AllCapture.under _ _).trans
    rw [abs_mul,abs_of_pos (hk 7)]
    exact (fl z hz).2
  have up := six_inward hk hs hp hz (low z hz) i c top bot (AllCapture.hit _) mn eq fj
    (mul_nonneg (speed_pos hk he hr).le mn)
  have zero : M ≤ 0 := by
    by_contra! pos
    exact (mul_lt_mul_of_pos_right slow pos).not_ge up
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

#print axioms six_collapse

end
end GlobalEnvZ.Crossing.Net.SlowCore
