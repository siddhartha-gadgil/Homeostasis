import NetSlowCoreShiftFeed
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



set_option maxHeartbeats 2000000 in
theorem regular_work_bound (hk : ∀ i, 0 < k i) (pa : 0 < v 0)
    (box : SafeRange v u B) (inv : 1 ≤ T*(k 8*v 0)) (oi : 1 ≤ T*k 10)
    (c1 : k 1/k 0/k 2 ≤ T) (c2 : k 1/k 0*(k 3/k 2)/k 4 ≤ T)
    (ep : 0 ≤ ε) (et : ε ≤ T) :
    (regularWork k (v 0/3) v (u-v)-ε*(u-v) 7)^2 ≤ (26*T)^2*deviation (u-v) := by
  let z := u-v
  let Z := Real.sqrt (deviation z)
  have zn : 0 ≤ Z := Real.sqrt_nonneg _
  have zz : Z^2 = deviation z := Real.sq_sqrt (by unfold deviation; positivity)
  have row {a : ℝ} (h : a^2 ≤ deviation z) : |a| ≤ Z := by
    exact le_of_sq_le_sq (by rw [sq_abs,zz]; exact h) zn
  have rows : |z 0| ≤ Z ∧ |z 1| ≤ Z ∧ |z 2| ≤ Z ∧ |z 7| ≤ Z ∧ |Cut.total z| ≤ Z := by
    repeat' apply And.intro
    all_goals apply row; unfold deviation; linarith only [sq_nonneg (z 0),sq_nonneg (z 1),
      sq_nonneg (z 2),sq_nonneg (z 7),sq_nonneg (Cut.total z)]
  obtain ⟨a,b,c,h,g⟩ := rows
  have feed := regular_feed_bound hk pa box inv oi h g
  have tp := pos_of_mul_pos_left (zero_lt_one.trans_le oi) (hk 10).le
  have r : |z 0+z 7+z 1| ≤ 3*Z := by
    linarith only [abs_add_le (z 0) (z 7),abs_add_le (z 0+z 7) (z 1),a,b,h]
  have m : |mobile z| ≤ 4*Z := by
    unfold mobile
    linarith only [abs_add_le (z 0) (z 1),abs_add_le (z 0+z 1) (z 2),
      abs_add_le (z 0+z 1+z 2) (z 7),a,b,c,h]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have e : response k z/weight3 k = k 1/k 0/k 2*(z 0+z 7+z 1)+
      k 1/k 0*(k 3/k 2)/k 4*mobile z := by
    unfold response weight3
    field_simp
  have est : |regularWork k (v 0/3) v z-ε*z 7| ≤ 26*T*Z := by
    unfold regularWork
    rw [e]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < k 1/k 0/k 2),
      abs_mul,abs_of_pos (by positivity : 0 < k 1/k 0*(k 3/k 2)/k 4),abs_mul,abs_of_nonneg ep]
    change |regularFeed k (v 0/3) v z/k 8| ≤ 18*T*Z at feed
    linarith only [feed,mul_le_mul c1 r (abs_nonneg _) tp.le,
      mul_le_mul c2 m (abs_nonneg _) tp.le,mul_le_mul et h (abs_nonneg _) tp.le]
  have fin := pow_le_pow_left₀ (abs_nonneg _) est 2
  rw [sq_abs,mul_pow,zz] at fin
  exact fin

#print axioms regular_work_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
