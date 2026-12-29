import NetSlowCoreBoundaryWindowLowInputSeparation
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

variable {σ : ℝ}

structure Rare (k : Nine.Rates) (E R η σ δ : ℝ) : Prop where
  sep : Separation k η σ δ
  sp : 0 < σ
  tiny : 4*η ≤ σ
  small : σ ≤ 1/10000
  exchange : 100*σ*k 1 ≤ 1/100*k 0
  reserve : E ≤ η*(R-Growth.Y k-3*E)
  bind : k 5*(R+E) ≤ η*(k 6+k 7)
  clear : k 8*E ≤ η/2*(k 9+k 10)
  drive_small : input k ≤ η*k 0
  slow : 2*input k ≤ k 1
  aa : 2*input k*k 0 ≤ η/2*k 1*k 10
  ff : 2*input k ≤ η/2*k 1

theorem enlarge (d : Assumptions k m E R η S v) (lo : η ≤ σ) (hi : σ ≤ 1/100) :
    Assumptions k m E R σ S v :=
  ⟨d.hk,d.hm,d.he,d.ep.trans_le lo,hi,d.load.trans lo,
    d.exit.trans (mul_le_mul_of_nonneg_right lo (d.hk 10).le),d.core,d.stock,d.ref⟩

theorem rare_dual (d : Assumptions k m E R (η/2) S v) (r : Rare k E R η σ δ)
    (pos : 0 < M) (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) : Dual k M η σ S v := by
  have ep : 0 < η := by linarith [d.ep]
  refine ⟨pos,r.sp,r.tiny,all,?_,?_,?_,(div_le_iff₀ (d.hk 0)).mpr
    ((drive_bounds d.hk).2.1.trans r.drive_small)⟩
  · intro z hz
    have n := d.core.nonneg _ hz
    have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
    linarith only [te,n 0,n 1,n 2,n 5,n 7,r.reserve,
      mul_le_mul_of_nonneg_left (sensor_reserve d hz).2 ep.le]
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
    linarith only [a,b,c,mul_le_mul_of_nonneg_left lim p.le,mul_le_mul_of_nonneg_right r.bind pos.le,
      mul_nonneg d.hm (abs_nonneg (z 5-v 5))]
  intro u hu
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
  have b := tiny_mul (show k 8*v 6 ∈ Icc (0:ℝ) (η/2*(k 9+k 10+m)) from
    ⟨(mul_pos (d.hk 8) (vt 6)).le,output d r.slow r.aa r.ff⟩) (all z hz 0)
  have c := tiny_mul (show k 8*z 0 ∈ Icc (0:ℝ) (k 8*E) from
    ⟨mul_nonneg (d.hk 8).le (n 0),mul_le_mul_of_nonneg_left
      (by linarith only [te,n 1,n 2,n 3,n 5,n 7]) (d.hk 8).le⟩) (all z hz 6)
  have s := add_pos_of_pos_of_nonneg p d.hm
  apply le_of_mul_le_mul_left _ s
  linarith only [a,b,c,mul_le_mul_of_nonneg_left lim s.le,
    mul_le_mul_of_nonneg_right r.clear pos.le,mul_nonneg d.hm (mul_pos ep pos).le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rare_dual
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
