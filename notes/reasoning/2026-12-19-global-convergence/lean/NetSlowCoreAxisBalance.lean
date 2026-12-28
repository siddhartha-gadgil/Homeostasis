import NetSlowCoreAxisSensorBelow
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}



theorem sensor_balance (hk : ∀ i, 0 < k i)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) :
    v 0 ≤ E ∧ v 6-Cut.factor k*E ≤ E+R-Critical.W k v ∧
    m*(E+R-Critical.W k v) = k 8*Critical.β k*v 0*(Growth.Y k-v 6) := by
  have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have r : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have n := hp.1
  have a : v 0+v 7 ≤ E := by linarith only [e,n 1,n 2,n 3,n 5]
  have t : Critical.τ k ≤ 1 := by
    rw [Critical.τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [hk 4]
  refine ⟨by linarith only [a,n 7],?_,?_⟩
  · have b := mul_le_mul_of_nonneg_left a (Cut.factor_pos hk).le
    unfold Critical.W Cut.factor
    unfold Cut.factor at b
    linarith only [b,e,r,n 0,n 3,n 5,n 7,mul_pos (Critical.coeff hk).2.2.1 (n 0),
      mul_le_mul_of_nonneg_right t (n 2).le]
  have h := Critical.drift (m := m) (E := E) (R := R) hk v
  rw [show velocity k m E R v = 0 from funext hp.2,show Critical.W k 0 = 0 by
    simp [Critical.W] ] at h
  linarith only [h]

theorem sensor_shortfall (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (small : 4*Cut.factor k*E ≤ Growth.Y k)
    (near : (1-l)*Growth.Y k < v 6) (hl : l ≤ 1/4) :
    v 6 < Growth.Y k ∧ m < 2*l*(k 8*Critical.β k*E) := by
  obtain ⟨e,b,g⟩ := sensor_balance hk hp tp
  have p := Growth.Y_pos hk
  have h : Growth.Y k/2 < E+R-Critical.W k v := by
    linarith only [small,near,b,mul_le_mul_of_nonneg_right hl p.le]
  have a := (Critical.coeff hk).2.2.2
  have u := mul_pos a (hp.1 0)
  have y : v 6 < Growth.Y k := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ u.le
    rw [← g]
    exact mul_pos hm ((by positivity : 0 < Growth.Y k/2).trans h)
  refine ⟨y,?_⟩
  apply lt_of_mul_lt_mul_right _ p.le
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e a.le) (sub_pos.mpr y).le
  linarith only [g,z,mul_lt_mul_of_pos_left h hm,
    mul_lt_mul_of_pos_left near (mul_pos a ((hp.1 0).trans_le e))]

#print axioms sensor_balance
#print axioms sensor_shortfall
end
end GlobalEnvZ.Crossing.Net.SlowCore
