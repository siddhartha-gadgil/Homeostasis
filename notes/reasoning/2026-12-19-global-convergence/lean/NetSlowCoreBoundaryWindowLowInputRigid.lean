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

theorem coupled (d : Assumptions k m E R η S v) (q : Bounds k η M H S v)
    (hu : u ∈ S) {Z : ℝ} (top : ∀ x ∈ S, |x 0+x 7-(v 0+v 7)| ≤ Z) :
    |u 2-v 2| ≤ Z+2*η*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 2)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 2) v
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have f : (k 2+k 3+k 4+m)*(z 2-v 2) = k 2*((z 1-v 1)+(z 2-v 2)) := by
    have e := d.ref.hp.2 2
    simp [velocity,envz_field] at eq e
    linarith only [eq,e]
  have j : |(z 1-v 1)+(z 2-v 2)| ≤ Z+2*η*M := by
    rw [abs_le]
    constructor <;> linarith only [te,tv,abs_le.mp (top z hz),abs_le.mp (q.p z hz),abs_le.mp (q.c z hz)]
  have p := add_pos_of_pos_of_nonneg (add_pos (add_pos (d.hk 2) (d.hk 3)) (d.hk 4)) d.hm
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (d.hk 2)] at g
  apply le_of_mul_le_mul_left _ (d.hk 2)
  linarith only [g,mul_le_mul_of_nonneg_left j (d.hk 2).le,mul_le_mul_of_nonneg_left lim (d.hk 2).le,
    mul_nonneg (add_pos_of_pos_of_nonneg (add_pos (d.hk 3) (d.hk 4)) d.hm).le (abs_nonneg (z 2-v 2))]

theorem sensor (d : Assumptions k m E R η S v) (q : Bounds k η M H S v)
    (cap : H ≤ M/20) (ex : 100*η*k 1 ≤ k 0) (hu : u ∈ S) : |u 0-v 0| ≤ M/5 ∧ |u 2-v 2| ≤ M/8 := by
  obtain ⟨w,hw,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |x 0+x 7-(v 0+v 7)|) by fun_prop).continuousOn
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hw (F := fun x => x 0+x 7)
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
  let Z := |z 0+z 7-(v 0+v 7)|
  have top (x) (hx : x ∈ S) : |x 0+x 7-(v 0+v 7)| ≤ Z := (mx hx).trans lim
  have a : |(z 2-v 2)+(z 3-v 3)+(z 5-v 5)| ≤ Z+4*η*M := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (q.p _ hz),abs_le.mp (coupled d q hz top),abs_le.mp (q.c _ hz)]
  have b : Z ≤ M/10 := by
    apply le_of_mul_le_mul_left _ (d.hk 0)
    unfold Z at *
    linarith only [r,mul_nonneg d.hm (abs_nonneg (z 0+z 7-(v 0+v 7))),
      mul_le_mul_of_nonneg_left ((q.h z hz).trans cap) (d.hk 0).le,
      mul_le_mul_of_nonneg_left a (d.hk 1).le,mul_le_mul_of_nonneg_right ex q.pos.le,mul_pos (d.hk 0) q.pos]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (top u hu),b,abs_le.mp (q.h u hu),cap,q.pos]
  linarith only [coupled d q hu top,b,mul_le_mul_of_nonneg_right d.small q.pos.le,q.pos]

set_option maxHeartbeats 2000000 in
theorem rigid (d : Assumptions k m E R η S v) (r : Budget k m E η L S v) (hu : u ∈ S) :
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
    linarith only [input_bound d.hk (atp d all hz),
      mul_le_mul_of_nonneg_right d.exit pos.le]
  have q : Bounds k η M H S v := by
    refine ⟨pos,abs_nonneg _,all,fun _ hz => high hz,fun _ hz => (donor d r pos all hz).1,
      fun _ hz => (donor d r pos all hz).2,?_⟩
    intro z hz
    have hk := d.hk
    have eq : (1-τ k)*(k 3+k 4) = k 4 := by
      unfold τ
      linarith only [div_mul_cancel₀ (k 3) (add_pos (hk 3) (hk 4)).ne']
    have le : k 4*|z 2-v 2| ≤ min (k 2) (k 4)*M := by
      rw [min_mul_of_nonneg _ _ pos.le]
      exact le_min (by linarith only [atp d all hz,mul_nonneg (hk 3).le (abs_nonneg (z 2-v 2))])
        (mul_le_mul_of_nonneg_left (all z hz 2) (hk 4).le)
    apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
    linarith only [le,mul_le_mul_of_nonneg_right r.select pos.le,congrArg (fun a => a*|z 2-v 2|) eq]
  have cap := removal d q ft r.load r.gain hw le_rfl
  obtain ⟨a,t⟩ := sensor d q cap r.exchange hx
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
        abs_le.mp (q.h x hx),abs_le.mp (q.c x hx),abs_le.mp t,cap,pos,
        mul_le_mul_of_nonneg_right d.small pos.le]
  change M ≤ M/2 at small
  linarith

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rigid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
