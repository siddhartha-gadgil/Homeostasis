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

def feed (k : Nine.Rates) (m : ℝ) := k 2*k 4/(k 3+k 4+m)

theorem donor_cap (d : Assumptions k m E R η S v) (hu : u ∈ S) :
    u 3 ≤ E ∧ m*u 3 ≤ feed k m*E := by
  have n := d.core.nonneg _ hu
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  refine ⟨by linarith only [te,n 0,n 1,n 2,n 5,n 7],?_⟩
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => x 3+x 5) by fun_prop).continuousOn
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => f t 3+f t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have eq := loc.hasDerivAt_eq_zero ((j 3).add (j 5))
  rw [hf] at eq
  simp [velocity,envz_field] at eq
  have top : m*u 3 ≤ k 4*z 2 := by
    linarith only [eq,mul_le_mul_of_nonneg_left (mx hu) d.hm,mul_nonneg d.hm (n 5),
      mul_nonneg (d.hk 7).le (d.core.nonneg _ hz 5)]
  obtain ⟨w,hw,high,e⟩ := component_peak 2 d.core hz
  have nw := d.core.nonneg _ hw
  have tw : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (d.core.totals _ hw) 0
  simp [velocity,envz_field] at e
  have h := add_pos_of_pos_of_nonneg (add_pos (d.hk 3) (d.hk 4)) d.hm
  apply top.trans
  unfold feed
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  have le : (k 3+k 4+m)*z 2 ≤ k 2*E := by
    linarith only [e,mul_le_mul_of_nonneg_left (high z hz) h.le,
      mul_le_mul_of_nonneg_left (show w 1 ≤ E by linarith only [tw,nw 0,nw 2,nw 3,nw 5,nw 7]) (d.hk 2).le]
  linarith only [mul_le_mul_of_nonneg_left le (d.hk 4).le]

structure Rare (k : Nine.Rates) (m E R η σ δ : ℝ) : Prop where
  sep : Separation k η σ δ
  sp : 0 < σ
  tiny : 4*η ≤ σ
  small : σ ≤ 1/10000
  exchange : 100*σ*k 1 ≤ 1/100*k 0
  reserve : E ≤ η*(R-Growth.Y k-3*E) ∨ ∀ P : ℝ, P ≤ E → m*P ≤ feed k m*E → share k*k 5*P ≤ η*(drive k+m)
  bind : ∀ P : ℝ, P ≤ E → m*P ≤ feed k m*E → k 5*(R+P) ≤ η*(k 6+k 7+m)
  margin : Margin k (2*σ)
  drive_small : input k ≤ η*k 0
  slow : 2*input k ≤ k 1
  aa : 2*input k*k 0 ≤ η/2*k 1*k 10
  ff : 2*input k ≤ η/2*k 1

theorem enlarge (d : Assumptions k m E R η S v) (lo : η ≤ σ) (hi : σ ≤ 1/100) :
    Assumptions k m E R σ S v :=
  ⟨d.hk,d.hm,d.he,d.ep.trans_le lo,hi,d.load.trans lo,
    d.exit.trans (mul_le_mul_of_nonneg_right lo (d.hk 10).le),d.core,d.stock,d.ref⟩

theorem rare_dual (d : Assumptions k m E R (η/2) S v) (r : Rare k m E R η σ δ)
    (pos : 0 < M) (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) : Dual k m M η σ S v := by
  have ep : 0 < η := by linarith [d.ep]
  have w := (drive_bounds d.hk).2.1.trans d.exit
  refine ⟨pos,r.sp,r.tiny,all,?_,?_,(div_le_iff₀ (d.hk 10)).mpr
    (by linarith only [w,mul_pos ep (d.hk 10)]),(div_le_iff₀ (d.hk 0)).mpr
    ((drive_bounds d.hk).2.1.trans r.drive_small)⟩
  · intro z hz
    have n := d.core.nonneg _ hz
    have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
    have le : z 3 ≤ E := by linarith only [te,n 0,n 1,n 2,n 5,n 7]
    have j : 0 < share k*k 5 := mul_pos (div_pos (d.hk 7) (add_pos (d.hk 6) (d.hk 7))) (d.hk 5)
    rcases r.reserve with b|b
    · have a : z 3 ≤ η*v 4 := by
        linarith only [le,b,mul_le_mul_of_nonneg_left (sensor_reserve d hz).2 ep.le]
      linarith only [mul_le_mul_of_nonneg_left a j.le,
        mul_pos ep (add_pos_of_pos_of_nonneg (drive_bounds d.hk).1 d.hm)]
    linarith only [b _ le (donor_cap d hz).2,mul_pos (mul_pos ep j) (d.ref.hp.1 4)]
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
    have c := tiny_mul (show k 5*z 3 ∈ Icc (0:ℝ) (k 5*z 3) from
      ⟨mul_nonneg (d.hk 5).le (n 3),le_rfl⟩) (all z hz 4)
    have p := add_pos (d.hk 6) (d.hk 7)
    have a := (congrArg abs f).le.trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg p d.hm)] at a
    have pm := add_pos_of_pos_of_nonneg p d.hm
    apply le_of_mul_le_mul_left _ pm
    obtain ⟨l,h⟩ := donor_cap d hz
    linarith only [a,b,c,mul_le_mul_of_nonneg_left lim pm.le,mul_le_mul_of_nonneg_right (r.bind _ l h) pos.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rare_dual
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
