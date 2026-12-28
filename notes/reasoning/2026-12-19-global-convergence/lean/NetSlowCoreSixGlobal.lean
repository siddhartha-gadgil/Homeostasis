import NetSlowCoreSixOutput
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


def supplyCost (k : Nine.Rates) (m : ℝ) :=
  m+(k 4+m)*k 2/(k 3+k 4+m)

theorem supply_cost_pos (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) :
    0 < supplyCost k m := by
  exact add_pos_of_nonneg_of_pos hm (div_pos
    (mul_pos (add_pos_of_pos_of_nonneg (hk 4) hm) (hk 2))
    (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm))

set_option maxHeartbeats 1500000 in
theorem six_reserve (hk : ∀ i, 0 < k i) (he : 0 < E) (pm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v)
    (bound : m*v 7 ≤ s*E)
    (slow : (2*m*k 1+supplyCost k m*(k 0+2*m))*s ≤ m^2*k 1) :
    s*E ≤ m*v 0 := by
  by_contra! bad
  have a := hp.2 0
  have z := hp.2 1
  have t := hp.2 2
  have h := hp.2 7
  simp [envz_field] at a z t h
  have pos := add_pos (add_pos (hk 3) (hk 4)) pm
  have eq : supplyCost k m*v 1 = m*v 1+(k 4+m)*v 2 := by
    unfold supplyCost
    rw [add_mul,div_mul_eq_mul_div,add_right_inj,div_eq_iff pos.ne']
    linear_combination (k 4+m)*t
  have lo : m*E ≤ m*v 0+m*v 7+supplyCost k m*v 1 := by
    rw [eq]
    linarith only [a,z,t,h,mul_pos (hk 7) (hp.1 5)]
  have hi : m*k 1*v 1 ≤ (k 0+2*m)*(s*E) := by
    have e : k 1*v 1 = (k 0+m)*v 0+m*v 7 := by linarith only [a,h]
    linarith only [congrArg (fun r => m*r) e,
      mul_le_mul_of_nonneg_left bad.le (add_pos (hk 0) pm).le,
      mul_le_mul_of_nonneg_left bound pm.le]
  have p := mul_pos pm (hk 1)
  linarith only [mul_le_mul_of_nonneg_right slow he.le,
    mul_le_mul_of_nonneg_left lo p.le,mul_lt_mul_of_pos_left bad p,
    mul_le_mul_of_nonneg_left bound p.le,
    mul_le_mul_of_nonneg_left hi (supply_cost_pos hk pm.le).le]

theorem six_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (pm : 0 < m)
    (slow : (2*m*k 1+supplyCost k m*(k 0+2*m))*speed k E R ≤ m^2*k 1) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk pm he hr
  have tp := Critical.equilibrium_totals pm _ hp.2
  have p := mul_pos pm (hk 1)
  have below : speed k E R < m := by
    have cost := mul_pos (supply_cost_pos hk pm.le) (add_pos (hk 0) (mul_pos zero_lt_two pm))
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [slow,mul_pos cost (speed_pos hk he hr),mul_pos p pm]
  apply Cut.class_global hk he hr pm.le (by intro e; linarith)
  intro S hs _
  have bound := six_output hk he pm.le (core_with hs hp tp) (mem_insert v S)
  have reserve := six_reserve hk he pm hp (s := speed k E R)
    (by linarith only [bound,mul_pos pm (hp.1 6)]) slow
  have low (u) (hu : u ∈ S) : u 6 ≤ v 0 := by
    apply le_of_mul_le_mul_left _ pm
    linarith only [reserve,six_output hk he pm.le hs hu,mul_nonneg pm.le (hs.nonneg u hu 7)]
  exact fun u hu w hw => (six_collapse hk he hr pm.le hs hp tp below low hu).trans
    (six_collapse hk he hr pm.le hs hp tp below low hw).symm

#print axioms six_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
