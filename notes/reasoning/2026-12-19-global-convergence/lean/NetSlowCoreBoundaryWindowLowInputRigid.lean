import NetSlowCoreBoundaryWindowLowInputDonor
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

theorem sensor (d : Assumptions k m E R η S v) (q : Bounds η M H S v)
    (cap : H ≤ M/20) (hu : u ∈ S) : |u 0-v 0| ≤ M/5 := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 0+x 7)
    (by fun_prop) (fun _ _ a => (hasDerivAt_pi.mp a 0).add (hasDerivAt_pi.mp a 7)) v
  have f : (k 0+k 1+m)*((z 0+z 7)-(v 0+v 7)) =
      k 0*(z 7-v 7)-k 1*((z 2-v 2)+(z 3-v 3)+(z 5-v 5)) := by
    have a := d.ref.hp.2 0
    have b := d.ref.hp.2 7
    have tr := congrFun (d.core.totals _ hz) 0
    have tv := congrFun d.ref.tv 0
    simp [velocity,envz_field,envzCons] at eq a b tr tv
    linarith only [eq,a,b,congrArg (fun t => k 1*t) tr,congrArg (fun t => k 1*t) tv]
  have p := add_pos_of_pos_of_nonneg (add_pos (d.hk 0) (d.hk 1)) d.hm
  have r := (congrArg abs f).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (d.hk 0),abs_mul,abs_of_pos (d.hk 1)] at r
  have a : |(z 2-v 2)+(z 3-v 3)+(z 5-v 5)| ≤ M/20 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (q.p _ hz),abs_le.mp (q.t _ hz),
      abs_le.mp (q.c _ hz),mul_le_mul_of_nonneg_right d.small q.pos.le,q.pos]
  have b : |(u 0+u 7)-(v 0+v 7)| ≤ M/20 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [r,mul_le_mul_of_nonneg_left lim p.le,mul_nonneg d.hm q.pos.le,
      mul_le_mul_of_nonneg_left ((q.h z hz).trans cap) (d.hk 0).le,
      mul_le_mul_of_nonneg_left a (d.hk 1).le]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp (q.h u hu),cap,q.pos]

set_option maxHeartbeats 2000000 in
theorem rigid (d : Assumptions k m E R η S v) (r : Budget k E η L S v) (hu : u ∈ S) :
    u = v := by
  by_contra ne
  obtain ⟨x,hx,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => ‖z-v‖) by fun_prop).continuousOn
  let M := ‖x-v‖
  have pos : 0 < M := (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le (mx hu)
  have all (z) (hz : z ∈ S) (i) : |z i-v i| ≤ M := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z-v) i).trans (mx hz)
  obtain ⟨w,hw,high⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => |z 7-v 7|) by fun_prop).continuousOn
  let H := |w 7-v 7|
  have ft (z) (hz : z ∈ S) : k 4*|z 2-v 2| ≤ η*k 10*M := by
    linarith only [atp d all hz,mul_nonneg (d.hk 3).le (abs_nonneg (z 2-v 2)),
      mul_le_mul_of_nonneg_right d.exit pos.le]
  have q : Bounds η M H S v := by
    refine ⟨pos,abs_nonneg _,all,fun _ hz => high hz,fun _ hz => (donor d r pos all hz).1,
      fun _ hz => (donor d r pos all hz).2,?_⟩
    intro z hz
    apply le_of_mul_le_mul_left _ (add_pos (d.hk 3) (d.hk 4))
    linarith only [atp d all hz,mul_le_mul_of_nonneg_right r.select pos.le]
  have cap := removal d q ft r.load r.gain hw le_rfl
  have a := sensor d q cap hx
  have f := free d q ft hx
  have te : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (d.core.totals _ hx) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have tr : x 4+x 5+x 6+x 7 = R := congrFun (d.core.totals _ hx) 1
  have ts : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  have small : ‖x-v‖ ≤ M/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M/2)).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [te,tv,tr,ts,abs_le.mp a,abs_le.mp f,abs_le.mp (q.p x hx),
        abs_le.mp (q.h x hx),abs_le.mp (q.c x hx),abs_le.mp (q.t x hx),cap,pos,
        mul_le_mul_of_nonneg_right d.small pos.le]
  change M ≤ M/2 at small
  linarith

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rigid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
