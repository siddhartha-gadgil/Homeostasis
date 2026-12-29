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

variable {ε : ℝ}

structure Scale (k : Nine.Rates) (q ε : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  release : 20*k 0 ≤ ε*k 1
  adp : 20*q ≤ ε*k 1
  transfer : 20*q ≤ ε*k 7
  hydro : 20*q ≤ ε*k 10

theorem ratio_scale (h : Fast.Comparisons k q) (r : Scale k q ε) :
    ratio k ≤ ε/40 := by
  have p := h.pos
  rw [ratio,div_le_iff₀ (mul_pos (p 1) (add_pos (p 3) (p 4)))]
  linarith only [mul_le_mul_of_nonneg_right h.select (p 4).le,
    mul_le_mul_of_nonneg_right (show 20*k 4 ≤ ε*k 1 by linarith [r.adp,h.phos])
      (add_pos (p 3) (p 4)).le]

def cut (k : Nine.Rates) (ε : ℝ) := (1-ε/10)*β k

theorem production (h : Fast.Comparisons k q) (r : Scale k q ε) :
    k 8*β k*Growth.Y k ≤ ε*k 4/40 ∧ ratio k*k 0 ≤ ε*k 4/40 := by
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
    mul_le_mul_of_nonneg_right r.release (mul_pos (p 4) (add_pos (p 3) (p 4))).le]

theorem store_low (d : Base k m E R q S v) (r : Scale k q ε) (hu : u ∈ S) :
    ∃ w ∈ S, adjusted k (cut k ε) w ≤ adjusted k (cut k ε) u ∧
    (E+R ≤ adjusted k (cut k ε) w ∨ (w 6 ≤ (1+ε/9)*Growth.Y k ∧ 80*w 7 ≤ ε*E)) := by
  have hk := d.hk
  have c := d.core
  have cont : Continuous (adjusted k (cut k ε)) :=
    (continuous_W k).sub (continuous_const.mul (continuous_apply _))
  obtain ⟨w,hw,low⟩ := c.compact.exists_isMinOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨w,hw,low hu,?_⟩
  rcases le_or_gt (E+R) (adjusted k (cut k ε) w) with l|l
  · exact Or.inl l
  right
  obtain ⟨g,hg,cl,dg⟩ := c.lift w hw
  have loc : IsLocalMin (fun t => adjusted k (cut k ε) (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact low (cl t)
  have der := hasDerivAt_pi.mp (dg 0)
  have eq := loc.hasDerivAt_eq_zero ((W_deriv (k := k) g _ 0 der).sub
    ((der 7).const_mul (β k-cut k ε)))
  rw [hg,Critical.drift hk] at eq
  have row : velocity k m E R w 7 = k 8*w 0*w 6-(k 9+k 10+m)*w 7 := by
    simp [velocity,envz_field]
    ring
  rw [row] at eq
  have b : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have id : 0 = k 8*β k*w 0*((1-ε/10)*w 6-Growth.Y k)+ε*k 10*w 7/10+
      m*(E+R-adjusted k (cut k ε) w) := by
    unfold adjusted cut at *
    linarith only [eq,congrArg (fun r => ε*r*w 7) b]
  have n := c.nonneg _ hw
  have pos := (Critical.coeff hk).2.2.2
  have g0 := mul_nonneg pos.le (n 0)
  have j := mul_nonneg d.hm (sub_pos.mpr l).le
  have rho : 0 < 1-ε/10 := by linarith only [r.one]
  have bp := mul_nonneg (mul_pos r.pos (hk 10)).le (n 7)
  constructor
  · by_contra! bad
    have hi : 0 < (1-ε/10)*w 6-Growth.Y k := by
      linarith only [mul_lt_mul_of_pos_left bad rho,
        mul_nonneg (mul_pos r.pos (Growth.Y_pos hk)).le (sub_nonneg.mpr r.one)]
    rcases d.hm.eq_or_lt with h|h
    · subst m
      have a := Core.adp hk d.he c w hw (d.stock rfl w hw)
      linarith only [id,bp,mul_pos (mul_pos pos a) hi]
    linarith only [id,mul_nonneg g0 hi.le,mul_pos h (sub_pos.mpr l),bp]
  have te : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (c.totals w hw) 0
  apply le_of_mul_le_mul_left _ d.pq
  linarith only [id,j,mul_nonneg g0 (mul_nonneg rho.le (n 6)),
    mul_le_mul_of_nonneg_right (production d.kin r).1 (n 0),
    mul_le_mul_of_nonneg_right r.hydro (n 7),
    mul_le_mul_of_nonneg_left d.kin.phos (mul_nonneg r.pos.le (n 0)),
    mul_le_mul_of_nonneg_left (show w 0 ≤ E by linarith only [te,n 1,n 2,n 3,n 5,n 7])
      (mul_pos d.pq r.pos).le]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.store_low
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
