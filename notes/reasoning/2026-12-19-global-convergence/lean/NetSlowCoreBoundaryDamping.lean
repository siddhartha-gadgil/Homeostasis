import NetSlowCoreBoundaryThreshold
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem damping (hk : ∀ i, 0 < k i) (g : Gauge k E R)
    (a : Species) (n : ∀ i, 0 ≤ a i) (ha : a 6 ≤ R) (hb : E/2 ≤ a 3) (z : Critical.W k a = 0)
    (d : Species) (hd : envzCons d = 0) :
    g.L (touch d (secantField k a a d)) ≤
      -(g.rate * Critical.W k (mag d)) := by
  have h := g.mono (majorize (E := E) (R := R) hk a a d n n)
  rw [map_add] at h
  have hn (i) : 0 ≤ testState a d i := by
    fin_cases i <;> simp [testState,abs_nonneg,n]
  have hv := g.decay (testState a d) R 0 hn (show a 6 ≤ R from ha)
    (Or.inr hb) le_rfl
  have hw : Critical.W k (testState a d) = Critical.W k (mag d) := by
    simp [Critical.W,testState,mag]
  have leak := leakage_bound g hk a d n hd
  rw [z,mul_zero,zero_mul] at leak
  rw [hw,zero_mul] at hv
  change g.L (touch d (secantField k a a d)) ≤ _
  rw [zero_sub] at hv
  exact h.trans ((add_le_of_nonpos_right leak).trans hv)

theorem touch_diff (d u v : Species) :
    touch d u - touch d v = touch d (u-v) := by
  funext i
  simp only [touch,Pi.sub_apply]
  split <;> ring

#print axioms damping
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
