import RadiiFastPeak
import RadiiProductive
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

variable {b : ℝ}

def penalty (k : Nine.Rates) (b : ℝ) := k 0+k 1+2*(1-b)*k 1

theorem penalty_pos (hk : ∀ i, 0 < k i) (ub : b ≤ 1) :
    0 < penalty k b := by
  unfold penalty
  exact add_pos_of_pos_of_nonneg (add_pos (hk 0) (hk 1))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ub)) (hk 1).le)

theorem fast_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p)
    (pb : 0 < b) (ub : b ≤ 1) (kin : k 4 ≤ b*(k 3+k 4+k 2*(1-b)))
    (occ : (2*(1-b)*k 1-m)*p 7 < (m+k 0+k 1)*p 0)
    (cost : (b*k 2+turnoverRate k p)*penalty k b ≤ m*(m+k 0+k 1)) :
    Robust.good (k,m,E,R) := by
  rcases le_total (k 0) (k 3+k 4) with lo|hi
  · apply productive hk hm he hr lo pb ub kin hp
    have tr := mul_pos (fraction_spec hk hp).1 (mul_pos (hk 8) (hp.1 6))
    have v : k 0+k 1 ≤ penalty k b :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ub)) (hk 1).le)
    exact (mul_le_mul_of_nonneg_left v (add_pos (mul_pos pb (hk 2)) tr).le).trans cost
  obtain ⟨q,u,e⟩ := fraction_spec hk hp
  apply weighted_global hk hm he hr hp q u e pb (penalty_pos hk ub) _ kin
  · rw [← mul_div_assoc,div_le_iff₀ (add_pos (add_pos hm (hk 0)) (hk 1))]
    exact cost
  intro S h s ns a front low box y hy
  exact fast_peak hk hm h hp ns a ub hi occ front low box y hy

theorem implied_occupancy (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (ub : b ≤ 1)
    (cap : penalty k b*inputRate k m ≤ k 1*m) :
    (2*(1-b)*k 1-m)*p 7 < (m+k 0+k 1)*p 0 := by
  have u : m*p 7 < inputRate k m*p 1 := by
    linarith only [input_dilution hk hm hp,mul_pos (hk 10) (hp.1 7)]
  have r : penalty k b*p 7 < k 1*p 1 := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [mul_lt_mul_of_pos_left u (penalty_pos hk ub),
      mul_le_mul_of_nonneg_right cap (hp.1 1).le]
  have a := hp.2 0
  have h := hp.2 7
  norm_num [velocity,envz_field] at a h
  unfold penalty at r
  linarith only [a,h,r,mul_pos (add_pos (hk 0) (hk 1)) (hp.1 7),mul_pos (hk 1) (hp.1 0)]

theorem order_free (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (pb : 0 < b) (ub : b ≤ 1) (kin : k 4 ≤ b*(k 3+k 4+k 2*(1-b)))
    (cap : penalty k b*inputRate k m ≤ k 1*m)
    (cost : penalty k b*(b*k 2) ≤ k 1*m) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  apply fast_global hk hm he hr hp pb ub kin (implied_occupancy hk hm hp ub cap)
  apply le_of_mul_le_mul_left _ (hk 1)
  linarith only [mul_lt_mul_of_pos_right (turnover_input hk hm hp) (penalty_pos hk ub),
    mul_le_mul_of_nonneg_left cap (add_pos (hk 0) hm).le,mul_le_mul_of_nonneg_left cost (hk 1).le]

#print axioms fast_global
#print axioms implied_occupancy
#print axioms order_free
end
end GlobalEnvZ.Width.Radii
