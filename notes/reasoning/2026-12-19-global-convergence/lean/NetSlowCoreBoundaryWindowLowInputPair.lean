import NetSlowCoreBoundaryWindowLowInputInterior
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

structure PairBounds (k : Nine.Rates) (η M : ℝ) (S : Set Species) (v : Species) : Prop where
  pos : 0 < M
  all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M
  c : ∀ z ∈ S, |z 5-v 5| ≤ η*M
  h : ∀ z ∈ S, |z 7-v 7| ≤ η*M
  t : ∀ z ∈ S, (1-τ k)*|z 2-v 2| ≤ η*M
  weak : drive k/k 10 ≤ η
  drive_small : drive k/k 0 ≤ η

theorem pair_bounds (d : Assumptions k m E R η S v)
    (pos : 0 < M) (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M)
    (bind : k 5*(R+E) ≤ η*(k 6+k 7)) (clear : 20*k 8*(E+R) ≤ η*(k 9+k 10))
    (sel : min (k 2) (k 4) ≤ η*(k 3+k 4)) (load : input k ≤ η*k 0) :
    PairBounds k η M S v := by
  have w := (drive_bounds d.hk).2.1
  refine ⟨pos,all,?_,?_,?_,(div_le_iff₀ (d.hk 10)).mpr (w.trans d.exit),
    (div_le_iff₀ (d.hk 0)).mpr (w.trans load)⟩
  · intro u hu
    obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F:=fun x => x 5)
      (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 5) v
    have t := d.ref.hp.2 5
    have f : (k 6+k 7+m)*(z 5-v 5) = k 5*v 4*(z 3-v 3)+k 5*z 3*(z 4-v 4) := by
      simp [velocity,envz_field] at eq t
      linarith only [eq,t]
    have vt := d.ref.hp.1
    have n := d.core.nonneg _ hz
    have tr : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
    have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
    have b := tiny_mul (show k 5*v 4 ∈ Icc (0:ℝ) (k 5*R) from
      ⟨(mul_pos (d.hk 5) (vt 4)).le,mul_le_mul_of_nonneg_left
        (by linarith only [tr,vt 5,vt 6,vt 7]) (d.hk 5).le⟩) (all z hz 3)
    have c := tiny_mul (show k 5*z 3 ∈ Icc (0:ℝ) (k 5*E) from
      ⟨mul_nonneg (d.hk 5).le (n 3),mul_le_mul_of_nonneg_left
        (by linarith only [te,n 0,n 1,n 2,n 5,n 7]) (d.hk 5).le⟩) (all z hz 4)
    have p := add_pos (d.hk 6) (d.hk 7)
    have a := (congrArg abs f).le.trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg p d.hm)] at a
    apply le_of_mul_le_mul_left _ p
    linarith only [a,b,c,mul_le_mul_of_nonneg_left lim p.le,mul_le_mul_of_nonneg_right bind pos.le,
      mul_nonneg d.hm (abs_nonneg (z 5-v 5))]

  · intro x hx
    obtain ⟨w,hw,mx⟩ := d.core.compact.exists_isMaxOn ⟨x,hx⟩
      (show Continuous (fun z : Species => |z 7-v 7|) by fun_prop).continuousOn
    have basic : Basic 1 M |w 7-v 7| S v :=
      ⟨pos,abs_nonneg _,all,fun _ hz => mx hz,fun z hz => by simpa using all z hz 3,
        fun z hz => by simpa using all z hz 5⟩
    exact (mx hx).trans ((light_error d basic clear hw le_rfl).trans (by linarith [mul_pos d.ep pos]))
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
  linarith only [le,mul_le_mul_of_nonneg_right sel pos.le,congrArg (fun a => a*|z 2-v 2|) eq]

theorem stock_error (hk : ∀ i, 0 < k i) (q : PairBounds k η M S v) (hu : u ∈ S) :
    |donorStock k u-donorStock k v-(u 3-v 3)| ≤ 6*η*M := by
  obtain ⟨gp,_,_,_,j⟩ := drive_bounds hk
  have b := tiny_mul (show 1-share k ∈ Icc (0:ℝ) 1 from
    ⟨by linarith [j.2],by linarith [j.1]⟩) (q.c u hu)
  have t (i) := tiny_mul (show drive k/k 0 ∈ Icc (0:ℝ) η from
    ⟨(div_pos gp (hk 0)).le,q.drive_small⟩) (q.all u hu i)
  have w (i) := tiny_mul (show drive k/k 10 ∈ Icc (0:ℝ) η from
    ⟨(div_pos gp (hk 10)).le,q.weak⟩) (q.all u hu i)
  have l := (tiny_mul (drive_bounds hk).2.2.2.1 (le_refl |u 2-v 2|)).trans (q.t u hu)
  unfold donorStock
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp (t 0),abs_le.mp (t 7),
    abs_le.mp (w 3),abs_le.mp (w 4),abs_le.mp l]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.stock_error
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
