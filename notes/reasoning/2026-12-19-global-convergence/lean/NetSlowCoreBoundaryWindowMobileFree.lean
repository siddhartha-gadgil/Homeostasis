import NetSlowCoreBoundaryWindowMobileQuick
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

set_option maxHeartbeats 900000 in
theorem delivered (d : Data k m E R q S v) (b : Bounds S v (smallW ((q+m)/k 10)) M)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) (hu : u ∈ S) :
    k 7*|u 5-v 5| ≤ 11599/200*q*M ∧ |u 5-v 5| < 29/10*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 5)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 5) v
  have t := d.ref.hp.2 5
  have f : (k 6+k 7+m)*(z 5-v 5) = k 5*v 4*(z 3-v 3)+k 5*z 3*(z 4-v 4) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have p := b.small hz b.first
  have g := b.small hz b.third.le
  have a : |z 3-v 3| ≤ 239/10*M := by rw [abs_sub_comm]; simpa [coord] using p
  have r : |z 4-v 4| ≤ 134*M := by
    simp [coord] at g
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp g,abs_le.mp a]
  have pos := mul_pos (d.hk 5) (d.ref.hp.1 4)
  have nn := mul_nonneg (d.hk 5).le (d.core.nonneg _ hz 3)
  have h := abs_add_le (k 5*v 4*(z 3-v 3)) (k 5*z 3*(z 4-v 4))
  rw [← f,abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (add_pos (d.hk 6) (d.hk 7)) d.hm),
    abs_mul,abs_of_pos pos,abs_mul,abs_of_nonneg nn] at h
  have flux : (k 6+k 7)*|u 5-v 5| ≤ 11599/200*(q+k 6*(q/k 7))*M := by
    linarith only [h,mul_le_mul_of_nonneg_left a pos.le,mul_le_mul_of_nonneg_left r nn,
      mul_le_mul_of_nonneg_right (donor_flux d hz) b.pos.le,
      mul_le_mul_of_nonneg_right slow b.pos.le,mul_pos pos b.pos,
      mul_nonneg d.hm (abs_nonneg (z 5-v 5)),
      mul_le_mul_of_nonneg_left lim (add_pos (d.hk 6) (d.hk 7)).le]
  have y : k 7*|u 5-v 5| ≤ 11599/200*q*M := by
    apply le_of_mul_le_mul_left _ (add_pos (d.hk 6) (d.hk 7))
    linarith only [mul_le_mul_of_nonneg_left flux (d.hk 7).le,
      congrArg (fun t => k 6*M*t) (mul_div_cancel₀ q (d.hk 7).ne')]
  refine ⟨y,?_⟩
  apply lt_of_mul_lt_mul_left _ (d.hk 7).le
  linarith only [y,mul_pos d.pq b.pos,mul_le_mul_of_nonneg_right d.kin.transfer b.pos.le]


set_option maxHeartbeats 900000 in
theorem nucleotide (d : Data k m E R q S v) (b : Bounds S v (smallW ((q+m)/k 10)) M)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) (hu : u ∈ S) :
    |u 1-v 1| < 56/5*M ∧ ((60*k 0 ≤ k 1 ∧ 60*q ≤ k 1) → |u 1-v 1| < 19/5*M) := by
  obtain ⟨w,hw,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |x 1-v 1|) by fun_prop).continuousOn
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hw (F := fun x => x 1)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 1) v
  have t := d.ref.hp.2 1
  have f : (k 1+k 2+m)*(z 1-v 1) =
      k 0*(z 0-v 0)+k 3*(z 2-v 2)+k 7*(z 5-v 5) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have x := b.small hz b.fifth
  have h := removal d b hz
  have a : |z 0-v 0| ≤ 166*M := by
    simp [coord] at x
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp x,abs_le.mp h]
  have y : k 3*|z 2-v 2| ≤ k 2*|z 1-v 1| := by
    obtain ⟨r,hr,er,high⟩ := at_extreme d.core hz (F := fun x => x 2)
      (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 2) v
    have pr := d.ref.hp.2 2
    have id : (k 3+k 4+m)*(r 2-v 2) = k 2*(r 1-v 1) := by
      simp [velocity,envz_field] at er pr
      linarith only [er,pr]
    have p := add_pos_of_pos_of_nonneg (add_pos (d.hk 3) (d.hk 4)) d.hm
    have g := congrArg abs id
    rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (d.hk 2)] at g
    linarith only [g,mul_le_mul_of_nonneg_left high (d.hk 3).le,
      mul_le_mul_of_nonneg_left ((mx hr).trans lim) (d.hk 2).le,
      mul_nonneg (d.hk 4).le (abs_nonneg (r 2-v 2)),mul_nonneg d.hm (abs_nonneg (r 2-v 2))]
  have l := d.kin
  have p := add_pos_of_pos_of_nonneg (add_pos (d.hk 1) (d.hk 2)) d.hm
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos p] at g
  have r := g.le.trans ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl))
  rw [abs_mul,abs_of_pos (d.hk 0),abs_mul,abs_of_pos (d.hk 3),
    abs_mul,abs_of_pos (d.hk 7)] at r
  have cap : k 1*|u 1-v 1| ≤ (166*k 0+11599/200*q)*M := by
    linarith only [r,y,mul_le_mul_of_nonneg_left ((mx hu).trans lim) (d.hk 1).le,
    mul_le_mul_of_nonneg_left a (d.hk 0).le,(delivered d b slow hz).1,
      mul_nonneg d.hm (abs_nonneg (z 1-v 1))]
  constructor
  · apply lt_of_mul_lt_mul_left _ (d.hk 1).le
    linarith only [cap,mul_le_mul_of_nonneg_right l.adp b.pos.le,
      mul_le_mul_of_nonneg_right l.release b.pos.le,mul_pos d.pq b.pos]
  intro extra
  apply lt_of_mul_lt_mul_left _ (d.hk 1).le
  linarith only [cap,mul_le_mul_of_nonneg_right extra.1 b.pos.le,
    mul_le_mul_of_nonneg_right extra.2 b.pos.le,mul_pos d.pq b.pos]

theorem atp (d : Data k m E R q S v) (b : Bounds S v (smallW ((q+m)/k 10)) M)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) (hu : u ∈ S) :
    |u 2-v 2| < 113/20*M ∧ ((60*k 0 ≤ k 1 ∧ 60*q ≤ k 1) → |u 2-v 2| < 19/10*M) := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F := fun x => x 2)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 2) v
  have t := d.ref.hp.2 2
  have f : (k 3+k 4+m)*(z 2-v 2) = k 2*(z 1-v 1) := by
    simp [velocity,envz_field] at eq t
    linarith only [eq,t]
  have p := add_pos_of_pos_of_nonneg (add_pos (d.hk 3) (d.hk 4)) d.hm
  have g := congrArg abs f
  rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (d.hk 2)] at g
  have high : 2*|u 2-v 2| ≤ |z 1-v 1| := by
    apply le_of_mul_le_mul_left _ (d.hk 2)
    linarith only [g,mul_le_mul_of_nonneg_left lim p.le,
      mul_le_mul_of_nonneg_right d.kin.select (abs_nonneg (u 2-v 2)),
      mul_nonneg d.hm (abs_nonneg (u 2-v 2))]
  have j := nucleotide d b slow hz
  constructor
  · linarith only [high,j.1,b.pos]
  intro strong
  linarith only [high,j.2 strong]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.atp
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
