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

variable {σ : ℝ}

theorem coupled (d : Assumptions k m E R η S v) (q : Basic σ M H S v)
    (hu : u ∈ S) {Z : ℝ} (top : ∀ x ∈ S, |x 0+x 7-(v 0+v 7)| ≤ Z) :
    |u 2-v 2| ≤ Z+2*σ*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 2)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 2) v
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have f : (k 2+k 3+k 4+m)*(z 2-v 2) = k 2*((z 1-v 1)+(z 2-v 2)) := by
    have e := d.ref.hp.2 2
    simp [velocity,envz_field] at eq e
    linarith only [eq,e]
  have j : |(z 1-v 1)+(z 2-v 2)| ≤ Z+2*σ*M := by
    rw [abs_le]
    constructor <;> linarith only [te,tv,abs_le.mp (top z hz),abs_le.mp (q.p z hz),abs_le.mp (q.c z hz)]
  have p := add_pos_of_pos_of_nonneg (add_pos (add_pos (d.hk 2) (d.hk 3)) (d.hk 4)) d.hm
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (d.hk 2)] at g
  apply le_of_mul_le_mul_left _ (d.hk 2)
  linarith only [g,mul_le_mul_of_nonneg_left j (d.hk 2).le,mul_le_mul_of_nonneg_left lim (d.hk 2).le,
    mul_nonneg (add_pos_of_pos_of_nonneg (add_pos (d.hk 3) (d.hk 4)) d.hm).le (abs_nonneg (z 2-v 2))]

theorem sensor {W : ℝ} (d : Assumptions k m E R η S v) (q : Basic σ M H S v)
    (cap : H ≤ W*M/20) (ex : 100*σ*k 1 ≤ W*k 0) (sm : σ ≤ W/100) (pw : 0 < W) (hu : u ∈ S) : |u 0-v 0| ≤ W*M/5 ∧ |u 2-v 2| ≤ W*M/8 := by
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
  have a : |(z 2-v 2)+(z 3-v 3)+(z 5-v 5)| ≤ Z+4*σ*M := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (q.p _ hz),abs_le.mp (coupled d q hz top),abs_le.mp (q.c _ hz)]
  have b : Z ≤ W*M/10 := by
    apply le_of_mul_le_mul_left _ (d.hk 0)
    unfold Z at *
    linarith only [r,mul_nonneg d.hm (abs_nonneg (z 0+z 7-(v 0+v 7))),
      mul_le_mul_of_nonneg_left ((q.h z hz).trans cap) (d.hk 0).le,
      mul_le_mul_of_nonneg_left a (d.hk 1).le,mul_le_mul_of_nonneg_right ex q.pos.le,mul_pos (mul_pos pw (d.hk 0)) q.pos]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (top u hu),b,abs_le.mp (q.h u hu),cap,mul_pos pw q.pos]
  linarith only [coupled d q hu top,b,mul_le_mul_of_nonneg_right sm q.pos.le,mul_pos pw q.pos]

theorem light_peak {ρ : ℝ} (d : Assumptions k m E R η S v) (q : Basic σ M H S v)
    (tight : k 8*(E+R) ≤ ρ*(k 9+k 10)) (hu : u ∈ S) (mx : H ≤ |u 7-v 7|) :
    H ≤ ρ*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 7)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 7) v
  have tr : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have id : (k 9+k 10+m)*(z 7-v 7) = k 8*v 6*(z 0-v 0)+k 8*z 0*(z 6-v 6) := by
    have a := d.ref.hp.2 7
    simp [velocity,envz_field] at eq a
    linarith only [eq,a]
  have n := d.core.nonneg _ hz
  have p := add_pos (d.hk 9) (d.hk 10)
  have a := (congrArg abs id).le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg p d.hm)] at a
  have vt := d.ref.hp.1
  have b := tiny_mul (show k 8*v 6 ∈ Icc (0:ℝ) (k 8*R) from
    ⟨(mul_pos (d.hk 8) (vt 6)).le,mul_le_mul_of_nonneg_left
      (by linarith only [tr,vt 4,vt 5,vt 7]) (d.hk 8).le⟩) (q.all _ hz 0)
  have c := tiny_mul (show k 8*z 0 ∈ Icc (0:ℝ) (k 8*E) from
    ⟨mul_nonneg (d.hk 8).le (n 0),mul_le_mul_of_nonneg_left
      (by linarith only [te,n 1,n 2,n 3,n 5,n 7]) (d.hk 8).le⟩) (q.all _ hz 6)
  apply le_of_mul_le_mul_left _ p
  linarith only [a,b,c,mul_le_mul_of_nonneg_left (mx.trans lim) p.le,
    mul_nonneg d.hm (abs_nonneg (z 7-v 7)),mul_le_mul_of_nonneg_right tight q.pos.le]

theorem light_error (d : Assumptions k m E R η S v) (q : Basic σ M H S v)
    (tight : 20*k 8*(E+R) ≤ η*(k 9+k 10)) (hu : u ∈ S) (mx : H ≤ |u 7-v 7|) :
    H ≤ η*M/20 := by
  have h := light_peak (ρ := η/20) d q (by linarith only [tight]) hu mx
  linarith only [h]

/- A nonzero maximum is impossible under either comparison alternative. -/
set_option maxHeartbeats 2000000 in
theorem supply_compare (d : Assumptions k m E R η S v)
    (small : σ ≤ η) (ex : 100*σ*k 1 ≤ k 0)
    (basic : Basic σ M H S v)
    (t : ∀ z ∈ S, (1-τ k)*|z 2-v 2| ≤ η*M)
    (alt : (Margin k η ∧ k 8*v 6 ≤ η*(k 9+k 10+m) ∧
      ∃ w ∈ S, H ≤ |w 7-v 7|) ∨ H ≤ M/20)
    (hx : x ∈ S) (atMax : ‖x-v‖ = M) : False := by
  have pos := basic.pos
  have all := basic.all
  have ft (z) (hz : z ∈ S) : k 4*|z 2-v 2| ≤ η*k 10*M := by
    linarith only [input_bound d.hk (atp d all hz),
      mul_le_mul_of_nonneg_right d.exit pos.le]
  have lifted : Basic η M H S v :=
    ⟨pos,basic.hp,all,basic.h,fun z hz => (basic.p z hz).trans (mul_le_mul_of_nonneg_right small pos.le),
      fun z hz => (basic.c z hz).trans (mul_le_mul_of_nonneg_right small pos.le)⟩
  have q : Bounds k η M H S v := ⟨lifted,t⟩
  have cap : H ≤ M/20 := by
    rcases alt with ⟨gain,load,w,hw,top⟩|cap
    · exact removal d q ft load gain hw top
    exact cap
  obtain ⟨a,t⟩ := sensor d basic (W:=1) (by simpa using cap) (by simpa using ex) (small.trans d.small) one_pos hx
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
  rw [atMax] at small
  linarith

set_option maxHeartbeats 2000000 in
theorem rigid_of (d : Assumptions k m E R η S v) (r : Budget k m E η σ L S v)
    (small : σ ≤ η)
    (est : ∀ {M H : ℝ} {w : Species}, Basic σ M H S v → w ∈ S → H ≤ |w 7-v 7| →
      ∀ z ∈ S, (1-τ k)*|z 2-v 2| ≤ η*M) (hu : u ∈ S) :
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
  have basic : Basic σ M H S v :=
    ⟨pos,abs_nonneg _,all,fun _ hz => high hz,fun _ hz => (donor d r pos all hz).1,
      fun _ hz => (donor d r pos all hz).2⟩
  exact supply_compare d small r.exchange basic (est basic hw le_rfl)
    (.inl ⟨r.gain,r.load,w,hw,le_rfl⟩) hx rfl

theorem rigid (d : Assumptions k m E R η S v) (r : Budget k m E η σ L S v)
    (small : σ ≤ η)
    (sel : min (k 2) (k 4) ≤ η*(k 3+k 4) ∨
      (20*k 8*(E+R) ≤ η*(k 9+k 10) ∧ 100*σ*k 1 ≤ η*k 0 ∧ σ ≤ η/100)) (hu : u ∈ S) :
    u = v := by
  apply rigid_of d r small _ hu
  intro M H w basic hw peak z hz
  have pos := basic.pos
  have all := basic.all
  rcases sel with sel|⟨tight,ex,sm⟩
  swap
  · have bound := light_error d basic tight hw peak
    have t := (sensor d basic bound ex sm d.ep hz).2
    linarith only [t,mul_nonneg (Critical.coeff d.hk).2.1.le (abs_nonneg (z 2-v 2)),mul_pos d.ep pos]
  have hk := d.hk
  have eq : (1-τ k)*(k 3+k 4) = k 4 := by
    unfold τ
    linarith only [div_mul_cancel₀ (k 3) (add_pos (hk 3) (hk 4)).ne']
  have le : k 4*|z 2-v 2| ≤ min (k 2) (k 4)*M := by
    rw [min_mul_of_nonneg _ _ pos.le]
    exact le_min (by linarith only [atp d all hz,mul_nonneg (hk 3).le (abs_nonneg (z 2-v 2))])
      (mul_le_mul_of_nonneg_left (all z hz 2) (hk 4).le)
  apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
  linarith only [le,mul_le_mul_of_nonneg_right sel pos.le,congrArg (fun a => a*|z 2-v 2|) eq]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.supply_compare
#print axioms Rim.Window.LowInput.rigid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
