import NetSlowCoreBoundaryWindowLowInputFace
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

theorem face_ceiling (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (f : Face k m E R η M σ s L S v x) (hv : v 6 ≤ Growth.Y k) (small : σ ≤ 1) :
    m*σ^2 ≤ 52*share k*k 5*(E+R)*η := by
  let a := v 6/Growth.Y k
  have yp := Growth.Y_pos d.hk
  have ha : a ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (d.ref.hp.1 6) yp).le,(div_le_one yp).mpr hv⟩
  have link : a*Growth.Y k = v 6 := div_mul_cancel₀ _ yp.ne'
  obtain ⟨lo,cap,large,rate⟩ := face_bounds d q f
  have pm := mul_pos d.ep q.pos
  have sp : 0 < σ := by linarith [f.gap,d.ep]
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨x,f.point⟩
    (show Continuous (fun u : Species => s*(regulator k a v-regulator k a u))
      by unfold regulator receive Critical.W donorStock; fun_prop).continuousOn
  obtain ⟨y,hy,mem,dy⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => s*(regulator k a v-regulator k a (y t))) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hy]
    exact mx (mem t)
  have dr := loc.hasDerivAt_eq_zero (((regulator_deriv (a:=a) (k:=k) (dy 0)).const_sub
    (regulator k a v)).const_mul s)
  rw [hy] at dr
  have sn : s ≠ 0 := abs_ne_zero.mp (by rw [f.side]; norm_num)
  have eq : regulator k a (velocity k m E R z) = 0 := by
    simpa using (mul_eq_zero.mp dr).resolve_left sn
  have w : s*(z 4-x 4) ≤ 20*η*M := by
    have l : s*(regulator k a v-regulator k a x) ≤ s*(regulator k a v-regulator k a z) :=
      mx f.point
    linarith only [l,(side f.side (regulator_error d q ha f.point)).2,
      (side f.side (regulator_error d q ha hz)).1]
  have r := regulator_peak_cost d q hz f.side ha link eq (by linarith only [large,w,pm])
  have p := donor_peak_cost d q f.point f.side f.eq
  rw [mul_assoc m s,f.value] at p
  have j := mul_pos (div_pos (d.hk 7) (add_pos (d.hk 6) (d.hk 7))) (d.hk 5)
  change 0 < share k*k 5 at j
  have n := d.core.nonneg _ hz
  have nx := d.core.nonneg _ f.point
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tr : x 4+x 5+x 6+x 7 = R := congrFun (d.core.totals _ f.point) 1
  have hr : 0 ≤ R := by linarith only [tr,nx 4,nx 5,nx 6,nx 7]
  have cost : s*(z 3*z 4-x 3*x 4) ≤ 20*(E+R)*η*M := by
    have l : s*(z 3-x 3) ≤ 12*η*M := by
      linarith only [lo,(side f.side (cap z hz)).2]
    linarith only [mul_le_mul_of_nonneg_left w (n 3),mul_le_mul_of_nonneg_left l (nx 4),
      mul_le_mul_of_nonneg_right (show z 3 ≤ E by linarith only [te,n 0,n 1,n 2,n 5,n 7]) pm.le,
      mul_le_mul_of_nonneg_right (show x 4 ≤ R by linarith only [tr,nx 5,nx 6,nx 7]) pm.le,
      mul_nonneg hr pm.le]
  have gain : a*(s*(z 3-v 3))-s*(x 3-v 3) ≤ 12*η*M := by
    have g := tiny_mul ha (show |s*(z 3-v 3)| ≤ L+6*η*M by rw [abs_mul,f.side,one_mul]; exact cap z hz)
    linarith only [lo,abs_le.mp g]
  have t : m*σ ≤ 16*drive k*η+20*share k*k 5*(E+R)*η := by
    apply le_of_mul_le_mul_right _ q.pos
    linarith only [p,r,mul_le_mul_of_nonneg_left f.high d.hm,
      mul_le_mul_of_nonneg_left cost j.le,mul_le_mul_of_nonneg_left gain (drive_bounds d.hk).1.le]
  linarith only [mul_le_mul_of_nonneg_right t sp.le,mul_le_mul_of_nonneg_right rate d.ep.le,
    mul_le_mul_of_nonneg_right small (mul_pos (mul_pos j (add_pos_of_pos_of_nonneg d.he hr)) d.ep).le,
    mul_nonneg (mul_nonneg j.le hr) d.ep.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.face_ceiling
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
