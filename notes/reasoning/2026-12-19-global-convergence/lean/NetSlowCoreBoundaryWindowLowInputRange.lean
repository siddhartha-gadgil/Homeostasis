import NetSlowCoreBoundaryWindowLowInputDeviation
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

theorem offset_ends (d : Assumptions k m E R η S v) (hu : u ∈ S) (l n w : ℝ) (nw : w ≠ 0) :
    ∃ z ∈ S, offset l n (velocity k m E R z) = 0 ∧ w*offset l n u ≤ w*offset l n z := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun t => w*offset l n t) by unfold offset; fun_prop).continuousOn
  refine ⟨z,hz,?_,mx hu⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => w*offset l n (f t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have e := loc.hasDerivAt_eq_zero ((offset_deriv (df 0) l n).const_mul w)
  rw [hf] at e
  exact (mul_eq_zero.mp e).resolve_left nw

theorem offset_excursion (d : Assumptions k m E R η S v)
    (ep : 0 < ε) (small : 200*k 2 ≤ ε*k 0) (slow : 200*k 2*(R+E) ≤ ε*E*k 10)
    (hu : u ∈ S) (hx : x ∈ S) (top : ∀ z ∈ S, z 3+z 5 ≤ L) :
    u 2-x 2 ≤ L+5*ε*E/100 := by
  obtain ⟨a,n,ap,np,id,link,le⟩ := coefficients d
  have al : 200*a ≤ ε := by apply le_of_mul_le_mul_right _ (d.hk 0); linarith only [small,le]
  have r : 0 ≤ R := by
    have t : u 4+u 5+u 6+u 7 = R := congrFun (d.core.totals _ hu) 1
    rw [← t]
    have h := d.core.nonneg u hu
    exact add_nonneg (add_nonneg (add_nonneg (h 4) (h 5)) (h 6)) (h 7)
  have nl : 200*n*(R+E) ≤ ε*E := by
    apply le_of_mul_le_mul_right _ (d.hk 10)
    linarith only [slow,mul_le_mul_of_nonneg_right (link.le.trans le) (add_nonneg r d.he.le)]
  have p := mul_pos ep d.he
  have te (w) (hw : w ∈ S) : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (d.core.totals _ hw) 0
  have err (w) (hw : w ∈ S) : |n*(w 4-w 3)| ≤ ε*E/200 ∧ |offset a n w-w 2| ≤ ε*E/100 := by
    have h := d.core.nonneg w hw
    have t : w 4+w 5+w 6+w 7 = R := congrFun (d.core.totals _ hw) 1
    have j : |n*(w 4-w 3)| ≤ ε*E/200 := by
      rw [abs_le]
      constructor <;> linarith only [nl,mul_le_mul_of_nonneg_left
        (show w 4+w 3 ≤ R+E by linarith [te w hw,h 0,h 1,h 2,h 5,h 6,h 7]) np.le,
        mul_nonneg np.le (h 3),mul_nonneg np.le (h 4)]
    refine ⟨j,?_⟩
    unfold offset
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp j,p,mul_le_mul_of_nonneg_right al d.he.le,
      mul_nonneg ap.le (add_nonneg (h 0) (h 7)),mul_le_mul_of_nonneg_left
        (show w 0+w 7 ≤ E by linarith [te w hw,h 1,h 2,h 3,h 5]) ap.le]
  obtain ⟨z,hz,ez,high⟩ := offset_ends d hu a n 1 one_ne_zero
  obtain ⟨y,hy,ey,low⟩ := offset_ends d hx a n (-1) (by norm_num)
  have t : z 2-y 2 ≤ L+ε*E/100 := by
    apply offset_order d ap np id link (te z hz) (te y hy) (ez.trans ey.symm)
    · linarith only [top y hy,d.core.nonneg _ hy 3,d.core.nonneg _ hy 5,p]
    · linarith only [top y hy,d.core.nonneg _ hz 3,d.core.nonneg _ hz 5,p]
    linarith only [abs_le.mp (err z hz).1,abs_le.mp (err y hy).1,top y hy,
      d.core.nonneg _ hy 3,d.core.nonneg _ hy 5]
  linarith only [high,low,t,abs_le.mp (err z hz).2,abs_le.mp (err y hy).2,
    abs_le.mp (err u hu).2,abs_le.mp (err x hx).2]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.offset_excursion
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
