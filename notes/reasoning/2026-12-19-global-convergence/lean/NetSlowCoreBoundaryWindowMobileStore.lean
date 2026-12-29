import NetSlowCoreBoundaryWindowMobileGlobal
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

def cut (k : Nine.Rates) := 9/10*β k

theorem production (h : Fast.Comparisons k q) :
    k 8*β k*Growth.Y k ≤ k 4/40 ∧ ratio k*k 0 ≤ k 4/40 := by
  have p := h.pos
  have e : k 8*β k*Growth.Y k = ratio k*k 0 := by
    have a := p 1
    have b := p 3
    have c := p 4
    have f := p 8
    have g := p 9
    have i := p 10
    unfold β Growth.Y envzACRValue ratio
    field_simp
  rw [e,and_self]
  rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (p 1) (add_pos (p 3) (p 4)))]
  linarith only [mul_le_mul_of_nonneg_right h.select (mul_pos (p 4) (p 0)).le,
    mul_le_mul_of_nonneg_right h.release (mul_pos (p 4) (add_pos (p 3) (p 4))).le]

theorem store_low (d : Base k m E R q S v) (hu : u ∈ S) :
    ∃ w ∈ S, adjusted k (cut k) w ≤ adjusted k (cut k) u ∧
    (E+R ≤ adjusted k (cut k) w ∨ (w 6 ≤ 10/9*Growth.Y k ∧ 80*w 7 ≤ E)) := by
  have hk := d.hk
  have c := d.core
  have cont : Continuous (adjusted k (cut k)) :=
    (continuous_W k).sub (continuous_const.mul (continuous_apply _))
  obtain ⟨w,hw,low⟩ := c.compact.exists_isMinOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨w,hw,low hu,?_⟩
  rcases le_or_gt (E+R) (adjusted k (cut k) w) with l|l
  · exact Or.inl l
  right
  obtain ⟨g,hg,cl,dg⟩ := c.lift w hw
  have loc : IsLocalMin (fun t => adjusted k (cut k) (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact low (cl t)
  have der := hasDerivAt_pi.mp (dg 0)
  have eq := loc.hasDerivAt_eq_zero ((W_deriv (k := k) g _ 0 der).sub
    ((der 7).const_mul (β k-cut k)))
  rw [hg,Critical.drift hk] at eq
  have row : velocity k m E R w 7 = k 8*w 0*w 6-(k 9+k 10+m)*w 7 := by
    simp [velocity,envz_field]
    ring
  rw [row] at eq
  have b : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have id : 0 = k 8*β k*w 0*(9/10*w 6-Growth.Y k)+k 10*w 7/10+
      m*(E+R-adjusted k (cut k) w) := by
    unfold adjusted cut at *
    linarith only [eq,congrArg (fun r => r*w 7) b]
  have n := c.nonneg _ hw
  have pos := (Critical.coeff hk).2.2.2
  have g0 := mul_nonneg pos.le (n 0)
  have j := mul_nonneg d.hm (sub_pos.mpr l).le
  constructor
  · by_contra! bad
    have hi : 0 < 9/10*w 6-Growth.Y k := by linarith only [bad]
    rcases d.hm.eq_or_lt with h|h
    · subst m
      have a := Core.adp hk d.he c w hw (d.stock rfl w hw)
      linarith only [id,mul_nonneg (hk 10).le (n 7),mul_pos (mul_pos pos a) hi]
    linarith only [id,mul_nonneg g0 hi.le,mul_pos h (sub_pos.mpr l),mul_nonneg (hk 10).le (n 7)]
  have te : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (c.totals w hw) 0
  apply le_of_mul_le_mul_left _ d.pq
  linarith only [id,j,mul_nonneg g0 (n 6),mul_le_mul_of_nonneg_right (production d.kin).1 (n 0),
    mul_le_mul_of_nonneg_right d.kin.hydro (n 7),mul_le_mul_of_nonneg_right d.kin.phos (n 0),
    mul_le_mul_of_nonneg_left (show w 0 ≤ E by linarith only [te,n 1,n 2,n 3,n 5,n 7]) d.pq.le]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.store_low
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
