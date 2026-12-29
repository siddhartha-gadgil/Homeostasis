import NetSlowCoreBoundaryWindowLowInputSensor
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

variable {ε U : ℝ}

variable {r T σ q : ℝ}

theorem scarce_association (d : Assumptions k m E R η S v)
    (gap : Growth.Y k+r ≤ R) (rp : 0 < r) (ep : 0 < ε) (one : ε ≤ 1)
    (tiny : E ≤ U) (l : TransferLimits k r R η σ ε U L)
    (hu : u ∈ S) : k 5*u 3 ≤ min 1 (k 5)*L ∧ ε*r/2 ≤ v 4 := by
  have hk := d.hk
  have small := mul_le_mul_of_nonneg_right one rp.le
  have lo : ε*r/2 ≤ R-Growth.Y k-3*E := by linarith only [gap,l.small,small,tiny,d.he]
  refine ⟨?_,lo.trans (sensor_reserve d hu).2⟩
  have lp := d.he.trans_le (tiny.trans l.ul)
  rw [min_mul_of_nonneg _ _ lp.le]
  have bound (x) (hx : x ∈ S) : x 3+x 5 ≤ E := by
    have te : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (d.core.totals _ hx) 0
    have n := d.core.nonneg _ hx
    linarith only [te,n 0,n 1,n 2,n 7]
  refine le_min ?_ (mul_le_mul_of_nonneg_left ?_ (hk 5).le)
  · obtain ⟨z,hz,mx,eq⟩ := component_peak 3 d.core hu
    have n := d.core.nonneg _ hz
    have f := lo.trans (sensor_reserve d hz).1
    have qi : 0 < input k := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
    simp [velocity,envz_field] at eq
    apply le_of_mul_le_mul_right _ (half_pos (mul_pos ep rp))
    linarith only [eq,l.cost,input_bound hk (supply d hz),
      mul_le_mul_of_nonneg_left (show z 5 ≤ 2*U by linarith only [bound z hz,n 3,tiny,d.he]) (hk 6).le,
      mul_le_mul_of_nonneg_left (show E ≤ r by linarith only [d.he,tiny,l.small,small]) qi.le,
      mul_nonneg d.hm (n 3),mul_le_mul_of_nonneg_left f (mul_nonneg (hk 5).le (n 3)),
      mul_le_mul_of_nonneg_left (mx u hu) (mul_pos (mul_pos (hk 5) ep) rp).le]
  linarith only [bound u hu,d.core.nonneg _ hu 5,tiny,l.ul]

theorem scarce_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (gap : Growth.Y k+r ≤ R) (rp : 0 < r) (ep : 0 < ε) (one : ε ≤ 1)
    (pp : 0 < η) (tiny : E ≤ U) (l : TransferLimits k r R η σ ε U L) :
    Cut.ClassGlobal k m E R := by
  have hy : Growth.Y k < R := by linarith
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have d : Assumptions k m E R η S v :=
    ⟨hk,hm,he,pp,l.one,l.load,l.exit,c,st,⟨hp,tv⟩⟩
  have budget : Budget k m E η σ (min 1 (k 5)*L) S v := by
    refine ⟨output d l.slow l.aa l.ff,l.gain,by linarith only [l.exchange,mul_le_of_le_one_left (hk 0).le (show η ≤ 1 by linarith [l.one])],?_,l.complex,?_⟩
    · exact fun _ hz => (scarce_association d gap rp ep one tiny l hz).1
    linarith only [l.free,mul_le_mul_of_nonneg_left (scarce_association d gap rp ep one tiny l hx |>.2) (mul_pos (mul_pos l.sp (hk 5)) (hk 7)).le]
  have close (u) (h : u ∈ S) : u = v := by
    rcases l.weak with sel|sel
    · exact rigid d budget (by linarith [l.sm]) (Or.inl sel) h
    apply rigid_of d budget (by linarith [l.sm]) _ h
    intro M H w basic _ _ z hz
    linarith only [offset_error d basic sel.1 sel.2 l.sm hz,
      mul_nonneg (Critical.coeff hk).2.1.le (abs_nonneg (z 2-v 2))]
  exact (close x hx).trans (close u hu).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.scarce_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
