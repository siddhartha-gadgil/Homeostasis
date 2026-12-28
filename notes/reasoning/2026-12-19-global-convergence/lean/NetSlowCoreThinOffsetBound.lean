import NetSlowCoreThinOffsetPeak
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


def offsetCost (P : ℝ) := (2*P^4+1)*(spanCost P+P)+P

set_option maxHeartbeats 2000000 in
theorem offset_bound (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (w : ExchangeWindow k P) (nl : 0 ≤ L) (nw : 0 ≤ W)
    (fl : ∀ z ∈ S, k 7*|(z-v) 5| ≤ L)
    (shift : (k 9+k 10+k 8*v 0)*s = k 8*v 0)
    (out : ∀ z ∈ S, |s*(k 10*(z-v) 7-k 7*(z-v) 5)| ≤ W)
    (cap : ∀ z ∈ S, z 6 ≤ 2*Growth.Y k) :
    ∀ z ∈ S, |z 0-v 0| ≤ 2*offsetCost P*(L+W) := by
  obtain ⟨q,n,b,⟨z,hz,h⟩,a,c,f⟩ := offset_peaks hk hm hs hp hu fl shift out
  have pp := zero_lt_one.trans_le w.unit
  let r : Fin 6 → ℝ := fun i => if i = 0 then q 0+P*W else q i
  have a' : k 0*(r 1-r 0) ≤ k 1*(r 2-r 1) := by
    change k 0*(q 1-(q 0+P*W)) ≤ k 1*(q 2-q 1)
    linarith only [a,mul_le_mul_of_nonneg_right w.a nw]
  have c' : k 2*(r 2-r 1) ≤ k 3*(r 3-r 2)+(L+W) := by rw [← add_assoc]; exact c
  have x : q 1-q 0 ≤ (spanCost P+P)*(L+W) := by
    have g : q 1-(q 0+P*W) ≤ spanCost P*(L+W) :=
      (cumulative_delay hk w r a' c' f (add_nonneg nl nw)).1
    linarith only [g,mul_nonneg pp.le nl]
  have y : k 8*z 6 ≤ 2*P^4*(k 9+k 10) := by
    linarith only [setpoint_upper hk w,mul_le_mul_of_nonneg_left (cap z hz) (hk 8).le]
  have d : 1 ≤ P*(k 9+k 10) := by linarith only [w.oi,mul_pos pp (hk 9)]
  have t : q 0 ≤ (2*P^4*(spanCost P+P)+P)*(L+W) := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 9) (hk 10))
    have l : 0 ≤ (spanCost P+P)*(L+W) := by unfold spanCost carry; positivity
    linarith only [h,mul_nonneg (mul_pos (hk 8) (hp.1 0)).le (n 0),
      mul_le_mul_of_nonneg_left x (mul_nonneg (hk 8).le (hs.nonneg z hz 6)),
      mul_le_mul_of_nonneg_right y l,mul_le_mul_of_nonneg_right d (add_nonneg nl nw),nl]
  intro i hi
  have eq : i 0-v 0 = offsetSix s (i-v) 1-offsetSix s (i-v) 0 := by
    simp [offsetSix,six]
  rw [eq]
  apply (abs_sub _ _).trans
  unfold offsetCost
  have l : 0 ≤ (spanCost P+P)*(L+W) := by unfold spanCost carry; positivity
  linarith only [b i hi 1,b i hi 0,t,x,l]

#print axioms offset_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore
