import NetSlowCoreBoundaryExpansionDilution
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

def adjusted (k : Nine.Rates) (d : ℝ) (x : Species) :=
  Critical.W k x - (β k-d)*x 7

theorem minimum (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (c : Core k m E R S) (stock : m = 0 → ∀ w ∈ S, 0 < Critical.W k w)
    (pd : 0 < d) (bd : d ≤ β k) (pl : 0 ≤ L) (gain : β k * Growth.Y k ≤ d * L)
    (hx : x ∈ S) : R-L ≤ adjusted k d x := by
  have cont : Continuous (adjusted k d) :=
    (continuous_W k).sub (continuous_const.mul (continuous_apply _))
  obtain ⟨w,hw,low⟩ := c.compact.exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  apply le_trans _ (low hx)
  obtain ⟨g,hg,cl,dg⟩ := c.lift w hw
  have loc : IsLocalMin (fun t => adjusted k d (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact low (cl t)
  have der := hasDerivAt_pi.mp (dg 0)
  have eq := loc.hasDerivAt_eq_zero ((W_deriv (k := k) g _ 0 der).sub
    ((der 7).const_mul (β k-d)))
  rw [hg,Critical.drift hk] at eq
  have row : velocity k m E R w 7 = k 8*w 0*w 6-(k 9+k 10+m)*w 7 := by
    simp [velocity,envz_field]
    ring
  rw [row] at eq
  have n := c.nonneg w hw
  have a := (Critical.coeff hk).1
  have t := (Critical.coeff hk).2.1
  by_contra! bad
  have hy : L < w 6 := by
    have tot : w 4+w 5+w 6+w 7 = R := congrFun (c.totals w hw) 1
    unfold adjusted Critical.W at bad
    linarith only [bad,tot,n 0,n 1,mul_nonneg a.le (n 0),mul_nonneg t.le (n 2),
      mul_nonneg a.le (n 7),mul_nonneg pd.le (n 7)]
  have pos := sub_pos.mpr (gain.trans_lt (mul_lt_mul_of_pos_left hy pd))
  have b := mul_nonneg (mul_nonneg (sub_nonneg.mpr bd) (add_pos (hk 9) (hk 10)).le) (n 7)
  have e : 0 < E+R-adjusted k d w := by linarith
  unfold adjusted at e
  rcases hm.eq_or_lt with h|h
  · subst m
    have pa := Core.adp hk he c w hw (stock rfl w hw)
    linarith only [eq,b,mul_pos (mul_pos (hk 8) pa) pos]
  linarith only [eq,b,mul_nonneg (mul_nonneg (hk 8).le (n 0)) pos.le,mul_pos h e]

end Window
end Rim
#print axioms Rim.Window.minimum
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
