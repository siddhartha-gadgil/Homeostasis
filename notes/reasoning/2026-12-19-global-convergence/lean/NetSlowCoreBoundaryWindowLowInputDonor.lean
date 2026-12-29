import NetSlowCoreBoundaryWindowLowInputFree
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

structure Budget (k : Nine.Rates) (m E η L : ℝ) (S : Set Species) (v : Species) : Prop where
  load : k 8*v 6 ≤ η*(k 9+k 10+m)
  gain : 1000*η*k 8*E ≤ k 9+k 10
  select : min (k 2) (k 4) ≤ η*(k 3+k 4)
  exchange : 100*η*k 1 ≤ k 0
  donor : ∀ z ∈ S, k 5*z 3 ≤ L
  complex : input k+2*L ≤ η*k 7
  free : (input k+2*L)*(k 6+k 7) ≤ η*k 5*v 4*k 7

theorem atp (d : Assumptions k m E R η S v)
    (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) :
    (k 3+k 4)*|u 2-v 2| ≤ k 2*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 2)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 2) v
  have t := d.ref.hp.2 2
  have f : (k 3+k 4+m)*(z 2-v 2) = k 2*(z 1-v 1) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have p := add_pos (d.hk 3) (d.hk 4)
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg p d.hm),abs_mul,abs_of_pos (d.hk 2)] at g
  linarith only [g,mul_le_mul_of_nonneg_left lim p.le,mul_nonneg d.hm (abs_nonneg (z 2-v 2)),
    mul_le_mul_of_nonneg_left (all z hz 1) (d.hk 2).le]

set_option maxHeartbeats 1800000 in
theorem donor (d : Assumptions k m E R η S v) (r : Budget k m E η L S v) (pos : 0 < M)
    (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) :
    |u 3-v 3| ≤ η*M ∧ |u 5-v 5| ≤ η*M := by
  have cost (z) (hz : z ∈ S) := tiny_mul
    (show k 5*z 3 ∈ Icc (0:ℝ) L from ⟨mul_nonneg (d.hk 5).le (d.core.nonneg _ hz 3),r.donor z hz⟩)
    (all z hz 4)
  obtain ⟨w,hw,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |x 5-v 5|) by fun_prop).continuousOn
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hw (F := fun x => x 5)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 5) v
  have t := d.ref.hp.2 5
  have f : (k 6+k 7+m)*(z 5-v 5) = k 5*v 4*(z 3-v 3)+k 5*z 3*(z 4-v 4) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have p := mul_pos (d.hk 5) (d.ref.hp.1 4)
  have h := abs_add_le (k 5*v 4*(z 3-v 3)) (k 5*z 3*(z 4-v 4))
  rw [← f,abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (add_pos (d.hk 6) (d.hk 7)) d.hm),
    abs_mul,abs_of_pos p] at h
  obtain ⟨y,hy,py⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |x 3-v 3|) by fun_prop).continuousOn
  obtain ⟨x,hx,ex,top⟩ := at_extreme d.core hy (F := fun x => x 3)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 3) v
  have g : (k 5*v 4+m)*(x 3-v 3) = k 4*(x 2-v 2)+k 6*(x 5-v 5)-
      k 5*x 3*(x 4-v 4) := by
    have e := d.ref.hp.2 3
    simp [velocity,envz_field] at ex e
    linarith only [ex,e]
  have j := (congrArg abs g).le.trans ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg p d.hm),abs_mul,abs_of_pos (d.hk 4),
    abs_mul,abs_of_pos (d.hk 6)] at j
  have low : k 5*v 4*|x 3-v 3| ≤ input k*M+k 6*|z 5-v 5|+L*M := by
    linarith only [j,cost x hx,input_bound d.hk (atp d all hx),
      mul_le_mul_of_nonneg_left ((mx hx).trans lim) (d.hk 6).le,mul_nonneg d.hm (abs_nonneg (x 3-v 3))]
  have high : k 7*|z 5-v 5| ≤ (input k+2*L)*M := by
    linarith only [low,h,cost z hz,mul_le_mul_of_nonneg_left ((py hz).trans top) p.le,
      mul_nonneg d.hm (abs_nonneg (z 5-v 5))]
  constructor
  · apply ((py hu).trans top).trans
    apply le_of_mul_le_mul_left _ (mul_pos p (d.hk 7))
    have lp := (mul_nonneg (d.hk 5).le (d.core.nonneg _ hu 3)).trans (r.donor u hu)
    linarith only [mul_le_mul_of_nonneg_right low (d.hk 7).le,
      mul_le_mul_of_nonneg_left high (d.hk 6).le,mul_le_mul_of_nonneg_right r.free pos.le,
      mul_nonneg lp (mul_pos (d.hk 7) pos).le]
  apply ((mx hu).trans lim).trans
  apply le_of_mul_le_mul_left _ (d.hk 7)
  linarith only [high,mul_le_mul_of_nonneg_right r.complex pos.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.donor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
