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

variable {ε θ ξ : ℝ}

structure Scale (k : Nine.Rates) (q ε θ ξ : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  tp : 0 < θ
  xp : 0 < ξ
  upper : ε*ξ ≤ 1
  top : θ ≤ ε*ξ
  sel : 3*k 2 ≤ θ*(k 2+k 3+k 4)
  lim : ratio k ≤ ε/40
  prod : ratio k*k 0 ≤ ε*ξ*ε*k 4/40
  drain : ratio k*k 0 ≤ ε^2*k 10/800
  transfer : 20*θ*q ≤ ε*k 7
  hydro : 20*θ*q ≤ ε*k 10

def cut (k : Nine.Rates) (ε : ℝ) := (1-ε/10)*β k

theorem production (h : MobileRates k q) (r : Scale k q ε θ ξ) :
    k 8*β k*Growth.Y k ≤ ε^2*k 10/800 ∧ ratio k*k 0 ≤ ε*ξ*ε*k 4/40 := by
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
  rw [e]
  exact ⟨r.drain,r.prod⟩

theorem store_bound (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (c : Core k m E R S) (stock : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ep : 0 < ε) (one : ε ≤ 1) (drain : k 8*β k*Growth.Y k ≤ ε^2*k 10/800) (hu : u ∈ S) :
    ∃ w ∈ S, adjusted k (cut k ε) w ≤ adjusted k (cut k ε) u ∧
    (E+R ≤ adjusted k (cut k ε) w ∨ (w 6 ≤ (1+ε/9)*Growth.Y k ∧ 80*w 7 ≤ ε*E)) := by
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
  have j := mul_nonneg hm (sub_pos.mpr l).le
  have rho : 0 < 1-ε/10 := by linarith only [one]
  have bp := mul_nonneg (mul_pos ep (hk 10)).le (n 7)
  constructor
  · by_contra! bad
    have hi : 0 < (1-ε/10)*w 6-Growth.Y k := by
      linarith only [mul_lt_mul_of_pos_left bad rho,
        mul_nonneg (mul_pos ep (Growth.Y_pos hk)).le (sub_nonneg.mpr one)]
    rcases hm.eq_or_lt with h|h
    · subst m
      have a := Core.adp hk he c w hw (stock rfl w hw)
      linarith only [id,bp,mul_pos (mul_pos pos a) hi]
    linarith only [id,mul_nonneg g0 hi.le,mul_pos h (sub_pos.mpr l),bp]
  have te : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (c.totals w hw) 0
  apply le_of_mul_le_mul_left _ (mul_pos ep (hk 10))
  linarith only [id,j,mul_nonneg g0 (mul_nonneg rho.le (n 6)),
    mul_le_mul_of_nonneg_right drain (n 0),
    mul_le_mul_of_nonneg_left (show w 0 ≤ E by linarith only [te,n 1,n 2,n 3,n 5,n 7])
      (mul_pos (sq_pos_of_pos ep) (hk 10)).le]

theorem store_low (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (hu : u ∈ S) :
    ∃ w ∈ S, adjusted k (cut k ε) w ≤ adjusted k (cut k ε) u ∧
    (E+R ≤ adjusted k (cut k ε) w ∨ (w 6 ≤ (1+ε/9)*Growth.Y k ∧ 80*w 7 ≤ ε*E)) := by
  exact store_bound d.hk d.hm d.he d.core d.stock r.pos r.one (production d.kin r).1 hu

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.store_low
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
