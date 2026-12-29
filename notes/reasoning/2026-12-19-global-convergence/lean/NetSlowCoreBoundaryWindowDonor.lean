import NetSlowCoreBoundaryWindowStock
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

theorem reserve (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (c : Core k m E R S) (stock : m = 0 → ∀ w ∈ S, 0 < Critical.W k w)
    (pd : 0 < d) (bd : d ≤ β k) (pl : 0 ≤ L) (gain : β k * Growth.Y k ≤ d * L)
    (hx : x ∈ S) : R-L-(1+ratio k+d)*E+x 3+(1-τ k)*x 2 ≤ x 4 := by
  have h := minimum hk he hm c stock pd bd pl gain hx
  have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (c.totals _ hx) 0
  rw [← e]
  unfold adjusted Critical.W at h
  have n := c.nonneg x hx
  have q := (add_pos (Critical.coeff hk).1 pd).le
  linarith only [h,mul_nonneg pd.le (n 0),mul_nonneg q (n 1),mul_nonneg q (n 2),
    mul_nonneg q (n 3),mul_nonneg q (n 5)]

theorem component_peak (i : Fin 8) (c : Core k m E R S) (hx : x ∈ S) :
    ∃ w ∈ S, (∀ z ∈ S, z i ≤ w i) ∧ velocity k m E R w i = 0 := by
  obtain ⟨w,hw,mx⟩ := c.compact.exists_isMaxOn ⟨x,hx⟩
    (continuous_apply i).continuousOn
  refine ⟨w,hw,fun _ hz => mx hz,?_⟩
  obtain ⟨g,hg,mem,dg⟩ := c.lift w hw
  have loc : IsLocalMax (fun t => g t i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact mx (mem t)
  have der := hasDerivAt_pi.mp (dg 0) i
  rw [hg] at der
  exact loc.hasDerivAt_eq_zero der

set_option maxHeartbeats 1800000 in
theorem donor_bound {P : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (c : Core k m E R S) (stock : m = 0 → ∀ w ∈ S, 0 < Critical.W k w)
    (pd : 0 < d) (bd : d ≤ β k) (pl : 0 ≤ L) (gain : β k * Growth.Y k ≤ d * L)
    (pp : 0 < P) (feed : k 4 ≤ k 5*P*(1-τ k))
    (room : k 6*R ≤ (k 6+k 7)*(R-L-(1+ratio k+d)*E+P))
    (hx : x ∈ S) : x 3 ≤ P := by
  obtain ⟨w,hw,mx,dw⟩ := component_peak 3 c hx
  apply (mx x hx).trans
  by_contra! bad
  obtain ⟨z,hz,cz,dz⟩ := component_peak 5 c hx
  have n := c.nonneg w hw
  have q := c.nonneg z hz
  have r : z 4+z 5+z 6+z 7 = R := congrFun (c.totals _ hz) 1
  have u : z 4 ≤ R := by linarith [q 5,q 6,q 7]
  have b : z 3 ≤ w 3 := mx z hz
  have i := hk 6
  have j := hk 7
  have t := hk 5
  simp [velocity,envz_field] at dw dz
  have cb : (k 6+k 7)*w 5 ≤ k 5*w 3*R := by
    linarith only [dz,mul_nonneg hm (q 5),mul_le_mul_of_nonneg_left (cz w hw) (add_pos i j).le,
      mul_le_mul_of_nonneg_left (mul_le_mul b u (q 4) (n 3)) t.le]
  have g := reserve hk he hm c stock pd bd pl gain hw
  have a : 0 ≤ 1-τ k := by
    rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  have low : k 4*w 2+k 5*w 3*(R-L-(1+ratio k+d)*E+P) < k 5*w 3*w 4 := by
    have f := feed.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bad.le t.le) a)
    linarith only [mul_le_mul_of_nonneg_right f (n 2),
      mul_lt_mul_of_pos_left (show R-L-(1+ratio k+d)*E+P+(1-τ k)*w 2 < w 4 by
        linarith only [bad,g]) (mul_pos t (pp.trans bad))]
  have hi : k 5*w 3*(R-L-(1+ratio k+d)*E+P) < k 6*w 5 := by
    linarith only [low,dw,mul_nonneg hm (n 3)]
  linarith only [mul_lt_mul_of_pos_left hi (add_pos i j),
    mul_le_mul_of_nonneg_left room (mul_nonneg t.le (n 3)),mul_le_mul_of_nonneg_left cb i.le]

end Window
end Rim
#print axioms Rim.Window.donor_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
