import NetSlowCoreBoundaryWindowMobileStore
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
variable {q M ε θ ξ : ℝ} {w : Six}

def carry (k : Nine.Rates) (ε : ℝ) (x : Species) :=
  x 3+(1-ε*(k 7/(10*(k 6+k 7))))*x 5+
  (2*(1-τ k)+2*ratio k)*x 2+2*ratio k*x 1

theorem carry_peak (d : Base k m E R q S v) (hu : u ∈ S) :
    ∃ z ∈ S, carry k ε (velocity k m E R z) = 0 ∧ ∀ x ∈ S, carry k ε x ≤ carry k ε z := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (carry k ε) by unfold carry; fun_prop).continuousOn
  refine ⟨z,hz,?_,fun _ hx => mx hx⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => carry k ε (f t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have e := loc.hasDerivAt_eq_zero ((((j 3).add ((j 5).const_mul
    (1-ε*(k 7/(10*(k 6+k 7)))))).add ((j 2).const_mul (2*(1-τ k)+2*ratio k))).add
    ((j 1).const_mul (2*ratio k)))
  rwa [hf] at e

theorem carry_bounds (h : MobileRates k q) (r : Scale k q ε θ ξ) (n : ∀ i, 0 ≤ u i) :
    u 3+(1-ε/10)*u 5+(1-τ k)*u 2 ≤ carry k ε u ∧
    carry k ε u ≤ u 3+u 5+41/20*u 2+ε/20*u 1 := by
  have hk := h.pos
  have p := div_pos (hk 7) (mul_pos (by norm_num : (0:ℝ)<10) (add_pos (hk 6) (hk 7)))
  have j : k 7/(10*(k 6+k 7)) ≤ 1/10 := (div_le_iff₀
    (mul_pos (by norm_num) (add_pos (hk 6) (hk 7)))).mpr (by linarith [hk 6])
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  obtain ⟨a,t,_,_⟩ := Critical.coeff hk
  unfold carry
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j r.pos.le) (n 5),mul_le_mul_of_nonneg_right tau (n 2),
      mul_nonneg a.le (n 2),mul_nonneg a.le (n 1)]
  linarith only [mul_nonneg (mul_pos r.pos p).le (n 5),mul_nonneg t.le (n 2),
    mul_le_mul_of_nonneg_right (MobileRates.ratio_le h) (n 2),mul_le_mul_of_nonneg_right (r.lim) (n 1)]

theorem margin (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (hu : u ∈ S) (hx : x ∈ S)
    (top : ∀ w ∈ S, carry k ε w ≤ carry k ε x) :
    R-(1+ε/9)*Growth.Y k-4/25*ε*E-carry k ε x ≤ u 4-u 3 := by
  have hk := d.hk
  have b := (Critical.coeff hk).2.2.1
  have bd : cut k ε ≤ β k := by unfold cut; linarith [mul_pos r.pos b]
  have low (z) (hz : z ∈ S) :
      E+R-(1+ε/9)*Growth.Y k-carry k ε x-9/80*ε*E ≤ adjusted k (cut k ε) z := by
    obtain ⟨w,hw,l,bad|⟨y,h⟩⟩ := store_low d r hz
    · have pos : 0 ≤ carry k ε x := by
        have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
        have nx := d.core.nonneg x hx
        linarith only [(carry_bounds d.kin r nx).1,nx 3,mul_nonneg (show 0≤1-ε/10 by linarith [r.one]) (nx 5),mul_le_mul_of_nonneg_right tau (nx 2)]
      linarith only [bad,l,pos,Growth.Y_pos hk,mul_pos r.pos (Growth.Y_pos hk),mul_pos r.pos d.he]
    have n := d.core.nonneg _ hw
    have te : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (d.core.totals _ hw) 0
    have tr : w 4+w 5+w 6+w 7 = R := congrFun (d.core.totals _ hw) 1
    have cc := (carry_bounds d.kin r n).1.trans (top w hw)
    have pp := (Critical.coeff hk).1.le
    have pa := mul_nonneg pp (add_nonneg (n 0) (n 7))
    have dp := mul_nonneg (show 0 ≤ cut k ε by unfold cut; exact mul_nonneg (by linarith [r.one]) b.le) (n 7)
    apply le_trans _ l
    unfold adjusted Critical.W
    linarith only [y,h,mul_le_mul_of_nonneg_left (show w 5 ≤ E by linarith [n 0,n 1,n 2,n 3,n 7]) r.pos.le,te,tr,cc,pa,dp,n 0,n 1,n 2,n 3,n 7]
  linarith only [free_from_store d hu bd r.pos (r.lim) r.tp r.sel r.hydro low,mul_pos r.pos d.he]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.margin
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
