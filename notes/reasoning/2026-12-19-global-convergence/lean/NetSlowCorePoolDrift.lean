import NetSlowCorePoolDiameter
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


def forcing (k : Nine.Rates) (z : Species) (i : Fin 4) :=
  (if i = 0 then 0 else -(k 4*z 2)) + (if i = 3 then k 10*z 7 else 0)

set_option maxHeartbeats 1400000 in
theorem inward_node (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (i : Fin 4) (d : ℝ) (top : ∀ a, d*(node (u-v) a-node (u-v) i) ≤ 0) :
    d*(node (vel k m E R u v) i + m*node (u-v) i - forcing k (u-v) i) ≤ 0 := by
  fin_cases i
  · simp [node,forcing]
  · have e : node (vel k m E R u v) 1 + m*node (u-v) 1 - forcing k (u-v) 1 =
        k 7*(node (u-v) 2-node (u-v) 1) := by
      simp [node,forcing,vel,velocity,envz_field]
      ring
    change d*(node (vel k m E R u v) 1 + m*node (u-v) 1 - forcing k (u-v) 1) ≤ 0
    rw [e,mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hk 7).le (top 2)
  · have e : node (vel k m E R u v) 2 + m*node (u-v) 2 - forcing k (u-v) 2 =
        k 6*(node (u-v) 1-node (u-v) 2)+k 5*u 4*(node (u-v) 0-node (u-v) 2)+
        k 5*v 3*(node (u-v) 3-node (u-v) 2) := by
      simp [node,forcing,vel,velocity,envz_field]
      ring
    change d*(node (vel k m E R u v) 2 + m*node (u-v) 2 - forcing k (u-v) 2) ≤ 0
    rw [e]
    change ∀ a, d*(node (u-v) a-node (u-v) 2) ≤ 0 at top
    linarith only [mul_nonpos_of_nonneg_of_nonpos (hk 6).le (top 1),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (hs.nonneg u hu 4)) (top 0),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (hp.1 3).le) (top 3)]
  · have e : node (vel k m E R u v) 3 + m*node (u-v) 3 - forcing k (u-v) 3 = 0 := by
      simp [node,forcing,vel,velocity,envz_field]
      ring
    change d*(node (vel k m E R u v) 3 + m*node (u-v) 3 - forcing k (u-v) 3) ≤ 0
    rw [e,mul_zero]

theorem drift_bound (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (i j : Fin 4) (eq : node (vel k m E R u v) i = node (vel k m E R u v) j)
    (mx : ∀ a b, node (u-v) a-node (u-v) b ≤ node (u-v) i-node (u-v) j) :
    m*(node (u-v) i-node (u-v) j) ≤ k 4*|(u-v) 2| + k 10*|(u-v) 7| := by
  have a := inward_node hk hs hp hu i 1 (fun l => by linarith only [mx l j])
  have b := inward_node hk hs hp hu j (-1) (fun l => by linarith only [mx i l])
  have aux (x : ℝ) (p q : Prop) [Decidable p] [Decidable q] :
      (if p then x else 0)-(if q then x else 0) ≤ |x| := by
    split_ifs <;> linarith only [le_abs_self x,neg_le_abs x,abs_nonneg x]
  have c := aux (-(k 4*(u-v) 2)) (i ≠ 0) (j ≠ 0)
  simp only [ne_eq,ite_not,abs_neg,abs_mul,abs_of_pos (hk 4)] at c
  have e := aux (k 10*(u-v) 7) (i = 3) (j = 3)
  rw [abs_mul,abs_of_pos (hk 10)] at e
  unfold forcing at a b
  linarith only [a,b,c,e,eq]

#print axioms drift_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
